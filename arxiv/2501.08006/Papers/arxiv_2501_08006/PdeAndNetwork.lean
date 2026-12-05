module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Chen, Kegan Li, Yiran Meng, Zhiyi
   Xiao, Pengqi Wu, "BIAN: A Deep Learning Method to Solve Inverse Problems Using Only Boundary
   Information", arXiv:2501.08006 (v1), https://arxiv.org/abs/2501.08006. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08006.Defs
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Variable-Coefficient Poisson Reformulation, Network Continuity, and Integral Kernels

This module formalizes the mathematical principles underlying BIAN from Section 2 and the
analytical benchmark of Section 4.1 of `arXiv:2501.08006v1`:

* The equivalent-source reformulation transforming $-\nabla \cdot (\varepsilon \nabla u) = f$
  into $-\Delta u = (f + \nabla \varepsilon \cdot \nabla u) / \varepsilon$ (`\label{eq2_3}`,
  `\label{eq2_4}`, `\label{eq2_20}`).
* Continuity of the cubic-ReLU residual blocks and two-block BIAN networks (`\label{eq2_12}`,
  `\label{eq2_14}`).
* Hölder continuity preservation under parametric integration (`\label{eq4_2}`).
* Verification of the analytical 2D variable-coefficient Laplace benchmark (`\label{eq3_1_1}`–
  `\label{eq3_1_3}`).

## Main declarations

* `Papers.«arxiv-2501.08006».divFlux2D`, `Papers.«arxiv-2501.08006».laplacian2D`,
  `Papers.«arxiv-2501.08006».equivSource2D`,
  `Papers.«arxiv-2501.08006».poisson_variable_coeff_iff_equiv_source`:
  equivalence between the variable-coefficient divergence PDE and the equivalent-source
  Poisson equation.
* `Papers.«arxiv-2501.08006».ResidualBlockParams.continuous_eval`,
  `Papers.«arxiv-2501.08006».BianNetParams.continuous_eval`:
  continuity of BIAN residual blocks and networks.
* `Papers.«arxiv-2501.08006».holderOnWith_setIntegral`:
  Hölder continuity of parametric integrals $\int_W k(w, x)\,d\nu(w)$.
* `Papers.«arxiv-2501.08006».benchmarkMedium`, `Papers.«arxiv-2501.08006».benchmarkSolution`,
  `Papers.«arxiv-2501.08006».benchmarkSolution_pde`:
  exact analytical verification of the Section 4.1 Laplace benchmark.

## Source correspondence

* `article.tex` (`arXiv:2501.08006v1`):
  Section 2, equations (2.2a)–(2.4), (2.12)–(2.14), (2.20); Section 3, equation (3.2);
  and Section 4.1, equations (4.1a)–(4.1c).
-/

public section

open scoped NNReal ENNReal
open MeasureTheory Set

namespace Papers.arxiv_2501_08006

/-! ### Variable-coefficient Poisson equivalent-source reformulation -/

/-- Two-dimensional divergence flux $\nabla \cdot (\varepsilon \nabla u)(x, y)$. -/
noncomputable def divFlux2D (ε u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t ↦ ε t y * deriv (fun s ↦ u s y) t) x +
    deriv (fun t ↦ ε x t * deriv (fun s ↦ u x s) t) y

/-- Two-dimensional Laplacian $\Delta u(x, y) = \partial_x^2 u(x, y) + \partial_y^2 u(x, y)$. -/
noncomputable def laplacian2D (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t ↦ deriv (fun s ↦ u s y) t) x +
    deriv (fun t ↦ deriv (fun s ↦ u x s) t) y

/-- Two-dimensional gradient inner product $\nabla \varepsilon(x, y) \cdot \nabla u(x, y)$. -/
noncomputable def gradDot2D (ε u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t ↦ ε t y) x * deriv (fun s ↦ u s y) x +
    deriv (fun t ↦ ε x t) y * deriv (fun s ↦ u x s) y

/-- Equivalent excitation source $g(x, y) = \frac{f(x, y) + \nabla \varepsilon(x, y) \cdot
\nabla u(x, y)}{\varepsilon(x, y)}$. -/
noncomputable def equivSource2D (ε u f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (f x y + gradDot2D ε u x y) / ε x y

/-- Product-rule expansion $\nabla \cdot (\varepsilon \nabla u) = \varepsilon \Delta u +
\nabla \varepsilon \cdot \nabla u$. -/
theorem divFlux2D_eq_mul_laplacian2D_add_gradDot2D {ε u : ℝ → ℝ → ℝ} {x y : ℝ}
    (hεx : DifferentiableAt ℝ (fun t ↦ ε t y) x)
    (hux : DifferentiableAt ℝ (fun t ↦ deriv (fun s ↦ u s y) t) x)
    (hεy : DifferentiableAt ℝ (fun t ↦ ε x t) y)
    (huy : DifferentiableAt ℝ (fun t ↦ deriv (fun s ↦ u x s) t) y) :
    divFlux2D ε u x y = ε x y * laplacian2D u x y + gradDot2D ε u x y := by
  unfold divFlux2D laplacian2D gradDot2D
  rw [deriv_fun_mul hεx hux, deriv_fun_mul hεy huy]
  ring

/-- Equivalence between $-\nabla \cdot (\varepsilon \nabla u)(x, y) = f(x, y)$ and
$-\Delta u(x, y) = g(x, y)$ whenever $\varepsilon(x, y) \neq 0$. -/
theorem poisson_variable_coeff_iff_equiv_source {ε u f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hε : ε x y ≠ 0)
    (hεx : DifferentiableAt ℝ (fun t ↦ ε t y) x)
    (hux : DifferentiableAt ℝ (fun t ↦ deriv (fun s ↦ u s y) t) x)
    (hεy : DifferentiableAt ℝ (fun t ↦ ε x t) y)
    (huy : DifferentiableAt ℝ (fun t ↦ deriv (fun s ↦ u x s) t) y) :
    -divFlux2D ε u x y = f x y ↔ -laplacian2D u x y = equivSource2D ε u f x y := by
  rw [divFlux2D_eq_mul_laplacian2D_add_gradDot2D hεx hux hεy huy]
  unfold equivSource2D
  constructor
  · intro h
    rw [eq_div_iff hε]
    linarith
  · intro h
    rw [eq_div_iff hε] at h
    linarith

/-! ### Continuity of BIAN residual blocks and networks -/

/-- Coordinatewise `cubicRelu` is continuous on `EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_vecCubicRelu {m : ℕ} :
    Continuous (vecCubicRelu : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) := by
  have heq : (vecCubicRelu : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) =
      fun x ↦ WithLp.toLp 2 (fun k ↦ cubicRelu (x k)) := by
    refine funext fun x ↦ ?_
    ext k
    simp
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
  exact continuous_cubicRelu.comp
    ((continuous_apply k).comp (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)))

/-- Continuity of an affine layer `affineLayer W b`. -/
theorem continuous_affineLayer {p q : ℕ} (W : Matrix (Fin q) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin q)) :
    Continuous (affineLayer W b) := by
  have heq : affineLayer W b =
      fun x ↦ WithLp.toLp 2 (fun k ↦ (∑ j : Fin p, W k j * x j) + b k) := by
    refine funext fun x ↦ ?_
    ext k
    simp
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin q ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
  refine Continuous.add ?_ continuous_const
  have hsum : ∀ s : Finset (Fin p),
      Continuous fun x : EuclideanSpace ℝ (Fin p) ↦ ∑ j ∈ s, W k j * x j := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using continuous_const
    | @insert a s ha ih =>
      have heq : (fun x : EuclideanSpace ℝ (Fin p) ↦ ∑ j ∈ insert a s, W k j * x j) =
          fun x ↦ W k a * x a + ∑ j ∈ s, W k j * x j := by
        ext x
        exact Finset.sum_insert ha
      rw [heq]
      refine (continuous_const.mul ((continuous_apply a).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ)))).add ih
  exact hsum Finset.univ

/-- Continuity of a single residual block `ResidualBlockParams.eval`. -/
theorem ResidualBlockParams.continuous_eval {m : ℕ} (p : ResidualBlockParams m) :
    Continuous p.eval := by
  have heq : p.eval = fun x ↦
      vecCubicRelu (affineLayer p.W₂ p.b₂ (vecCubicRelu (affineLayer p.W₁ p.b₁ x))) + x :=
    funext fun x ↦ p.eval_def x
  rw [heq]
  refine Continuous.add ?_ continuous_id
  refine continuous_vecCubicRelu.comp ?_
  refine (continuous_affineLayer p.W₂ p.b₂).comp ?_
  exact continuous_vecCubicRelu.comp (continuous_affineLayer p.W₁ p.b₁)

/-- Continuity of a two-block BIAN neural network `BianNetParams.eval`. -/
theorem BianNetParams.continuous_eval {nIn m nOut : ℕ} (θ : BianNetParams nIn m nOut) :
    Continuous θ.eval := by
  have heq : θ.eval = fun x ↦
      affineLayer θ.WOut θ.bOut
        (θ.block₂.eval (θ.block₁.eval (vecCubicRelu (affineLayer θ.WIn θ.bIn x)))) :=
    funext fun x ↦ θ.eval_def x
  rw [heq]
  refine (continuous_affineLayer θ.WOut θ.bOut).comp ?_
  refine θ.block₂.continuous_eval.comp ?_
  refine θ.block₁.continuous_eval.comp ?_
  exact continuous_vecCubicRelu.comp (continuous_affineLayer θ.WIn θ.bIn)

/-! ### Hölder continuity of parametric integrals -/

/-- If a parametric kernel $w \mapsto k(w, x)$ is integrable on a measurable set $W$ for every
$x \in S$ and satisfies `HolderOnWith L a (k w) S` for every $w \in W$, then
$x \mapsto \int_W k(w, x)\,d\nu(w)$ is Hölder continuous on $S$ with constant `ν.real W * L`. -/
theorem holderOnWith_setIntegral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {W : Set α} (hW_meas : MeasurableSet W) (hW : ν W ≠ ⊤)
    {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {L a : ℝ≥0} {k : α → EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : ∀ x ∈ S, IntegrableOn (fun w ↦ k w x) W ν)
    (hhold : ∀ w ∈ W, HolderOnWith L a (fun x ↦ k w x) S) :
    HolderOnWith (⟨ν.real W, ENNReal.toReal_nonneg⟩ * L) a
      (fun x ↦ ∫ w in W, k w x ∂ν) S := by
  intro x hx y hy
  rw [edist_dist, Real.dist_eq, ← integral_sub (hint x hx) (hint y hy)]
  have hnorm : ‖∫ w in W, (k w x - k w y) ∂ν‖ ≤
      ∫ _w in W, ((L : ℝ) * dist x y ^ (a : ℝ)) ∂ν := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on ((hint x hx).sub (hint y hy)).norm
      (integrableOn_const hW) hW_meas ?_
    intro w hw
    simpa [Real.norm_eq_abs] using holderOnWith_dist_le (hhold w hw) hx hy
  rw [setIntegral_const, smul_eq_mul, mul_comm (ν.real W)] at hnorm
  have hbound : ‖∫ w in W, (k w x - k w y) ∂ν‖ ≤
      ((⟨ν.real W, ENNReal.toReal_nonneg⟩ * L : ℝ≥0) : ℝ) * dist x y ^ (a : ℝ) := by
    change ‖∫ w in W, (k w x - k w y) ∂ν‖ ≤ ν.real W * (L : ℝ) * dist x y ^ (a : ℝ)
    linarith
  have hofReal := ENNReal.ofReal_le_ofReal hbound
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg a), ← edist_dist] at hofReal
  simpa [Real.norm_eq_abs] using hofReal

/-! ### Analytical 2D variable-coefficient Laplace benchmark (Section 4.1) -/

/-- Exact medium coefficient $\varepsilon(x, y) = \frac{1}{\pi} e^{\pi^2 (x - x^2) / 2}$ in
Section 4.1 (`\label{eq3_1_1}`). -/
noncomputable def benchmarkMedium (x _y : ℝ) : ℝ :=
  Real.exp (Real.pi ^ 2 * (x - x ^ 2) / 2) / Real.pi

/-- Exact analytical solution $u(x, y) = e^{\pi^2 (x^2 - x) / 2} \sin(\pi y)$ in
Section 4.1 (`\label{eq3_1_1}`–`\label{eq3_1_3}`). -/
noncomputable def benchmarkSolution (x y : ℝ) : ℝ :=
  Real.exp (Real.pi ^ 2 * (x ^ 2 - x) / 2) * Real.sin (Real.pi * y)

theorem benchmarkMedium_pos (x y : ℝ) : 0 < benchmarkMedium x y :=
  div_pos (Real.exp_pos _) Real.pi_pos

private lemma hasDerivAt_benchmarkSolution_x (x y : ℝ) :
    HasDerivAt (fun t ↦ benchmarkSolution t y)
      (Real.pi ^ 2 * (2 * x - 1) / 2 * benchmarkSolution x y) x := by
  have hpoly : HasDerivAt (fun t : ℝ ↦ Real.pi ^ 2 * (t ^ 2 - t) / 2)
      (Real.pi ^ 2 * (2 * x - 1) / 2) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - t) (2 * x - 1) x := by
      simpa using (hasDerivAt_pow 2 x).fun_sub (hasDerivAt_id x)
    have h2 := (h1.const_mul (Real.pi ^ 2)).div_const 2
    have hval : Real.pi ^ 2 * (2 * x - 1) / 2 = Real.pi ^ 2 * (2 * x - 1) / 2 := rfl
    rwa [hval] at h2
  have hexp : HasDerivAt (fun t ↦ Real.exp (Real.pi ^ 2 * (t ^ 2 - t) / 2))
      (Real.exp (Real.pi ^ 2 * (x ^ 2 - x) / 2) * (Real.pi ^ 2 * (2 * x - 1) / 2)) x :=
    hpoly.exp
  have hmul := hexp.mul_const (Real.sin (Real.pi * y))
  have hval : Real.exp (Real.pi ^ 2 * (x ^ 2 - x) / 2) * (Real.pi ^ 2 * (2 * x - 1) / 2) *
      Real.sin (Real.pi * y) = Real.pi ^ 2 * (2 * x - 1) / 2 * benchmarkSolution x y := by
    unfold benchmarkSolution
    ring
  rwa [hval] at hmul

private lemma benchmarkMedium_mul_benchmarkSolution (t y : ℝ) :
    benchmarkMedium t y * benchmarkSolution t y = Real.sin (Real.pi * y) / Real.pi := by
  unfold benchmarkMedium benchmarkSolution
  have hexp : Real.exp (Real.pi ^ 2 * (t - t ^ 2) / 2) *
      Real.exp (Real.pi ^ 2 * (t ^ 2 - t) / 2) = 1 := by
    rw [← Real.exp_add]
    have hzero : Real.pi ^ 2 * (t - t ^ 2) / 2 + Real.pi ^ 2 * (t ^ 2 - t) / 2 = 0 := by ring
    rw [hzero, Real.exp_zero]
  calc
    Real.exp (Real.pi ^ 2 * (t - t ^ 2) / 2) / Real.pi *
        (Real.exp (Real.pi ^ 2 * (t ^ 2 - t) / 2) * Real.sin (Real.pi * y))
      = (Real.exp (Real.pi ^ 2 * (t - t ^ 2) / 2) *
          Real.exp (Real.pi ^ 2 * (t ^ 2 - t) / 2)) * (Real.sin (Real.pi * y) / Real.pi) := by
          ring
    _ = Real.sin (Real.pi * y) / Real.pi := by rw [hexp, one_mul]

private lemma hasDerivAt_benchmarkSolution_y (x y : ℝ) :
    HasDerivAt (fun s ↦ benchmarkSolution x s)
      (Real.exp (Real.pi ^ 2 * (x ^ 2 - x) / 2) * (Real.pi * Real.cos (Real.pi * y))) y := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi y := by
    simpa using (hasDerivAt_id y).const_mul Real.pi
  have hsin : HasDerivAt (fun s ↦ Real.sin (Real.pi * s)) (Real.cos (Real.pi * y) * Real.pi) y :=
    hlin.sin
  have hmul := hsin.const_mul (Real.exp (Real.pi ^ 2 * (x ^ 2 - x) / 2))
  have hval : Real.exp (Real.pi ^ 2 * (x ^ 2 - x) / 2) * (Real.cos (Real.pi * y) * Real.pi) =
      Real.exp (Real.pi ^ 2 * (x ^ 2 - x) / 2) * (Real.pi * Real.cos (Real.pi * y)) := by
    ring
  rwa [hval] at hmul

/-- The analytical benchmark $(u, \varepsilon)$ satisfies $-\nabla \cdot (\varepsilon \nabla u)
= 0$ everywhere on $\mathbb{R}^2$ (`\label{eq3_1_1}`). -/
theorem benchmarkSolution_pde (x y : ℝ) :
    -divFlux2D benchmarkMedium benchmarkSolution x y = 0 := by
  have hfx : (fun t ↦ benchmarkMedium t y * deriv (fun s ↦ benchmarkSolution s y) t) =
      fun t ↦ Real.pi * (2 * t - 1) / 2 * Real.sin (Real.pi * y) := by
    ext t
    rw [(hasDerivAt_benchmarkSolution_x t y).deriv]
    calc
      benchmarkMedium t y * (Real.pi ^ 2 * (2 * t - 1) / 2 * benchmarkSolution t y)
        = (benchmarkMedium t y * benchmarkSolution t y) * (Real.pi ^ 2 * (2 * t - 1) / 2) := by
            ring
      _ = (Real.sin (Real.pi * y) / Real.pi) * (Real.pi ^ 2 * (2 * t - 1) / 2) := by
            rw [benchmarkMedium_mul_benchmarkSolution]
      _ = Real.pi * (2 * t - 1) / 2 * Real.sin (Real.pi * y) := by
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp [hpi]
  have hdx : HasDerivAt (fun t ↦ Real.pi * (2 * t - 1) / 2 * Real.sin (Real.pi * y))
      (Real.pi * Real.sin (Real.pi * y)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).sub_const 1
    have h2 := ((h1.const_mul Real.pi).div_const 2).mul_const (Real.sin (Real.pi * y))
    have hval : Real.pi * 2 / 2 * Real.sin (Real.pi * y) = Real.pi * Real.sin (Real.pi * y) := by
      ring
    rwa [hval] at h2
  have hfy : (fun t ↦ benchmarkMedium x t * deriv (fun s ↦ benchmarkSolution x s) t) =
      fun t ↦ Real.cos (Real.pi * t) := by
    ext t
    rw [(hasDerivAt_benchmarkSolution_y x t).deriv]
    unfold benchmarkMedium
    have hexp : Real.exp (Real.pi ^ 2 * (x - x ^ 2) / 2) *
        Real.exp (Real.pi ^ 2 * (x ^ 2 - x) / 2) = 1 := by
      rw [← Real.exp_add]
      have hzero : Real.pi ^ 2 * (x - x ^ 2) / 2 + Real.pi ^ 2 * (x ^ 2 - x) / 2 = 0 := by ring
      rw [hzero, Real.exp_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    calc
      Real.exp (Real.pi ^ 2 * (x - x ^ 2) / 2) / Real.pi *
          (Real.exp (Real.pi ^ 2 * (x ^ 2 - x) / 2) * (Real.pi * Real.cos (Real.pi * t)))
        = (Real.exp (Real.pi ^ 2 * (x - x ^ 2) / 2) *
            Real.exp (Real.pi ^ 2 * (x ^ 2 - x) / 2)) * Real.cos (Real.pi * t) := by
            field_simp [hpi]
      _ = Real.cos (Real.pi * t) := by rw [hexp, one_mul]
  have hdy : HasDerivAt (fun t ↦ Real.cos (Real.pi * t)) (-Real.pi * Real.sin (Real.pi * y)) y := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi y := by
      simpa using (hasDerivAt_id y).const_mul Real.pi
    have hcos := hlin.cos
    have hval : -Real.sin (Real.pi * y) * Real.pi = -Real.pi * Real.sin (Real.pi * y) := by ring
    rwa [hval] at hcos
  unfold divFlux2D
  rw [hfx, hfy, hdx.deriv, hdy.deriv]
  ring

/-- Dirichlet boundary values $u(0, y) = u(1, y) = \sin(\pi y)$ (`\label{eq3_1_2}`). -/
theorem benchmarkSolution_bc_left_right (y : ℝ) :
    benchmarkSolution 0 y = Real.sin (Real.pi * y) ∧
      benchmarkSolution 1 y = Real.sin (Real.pi * y) := by
  unfold benchmarkSolution
  norm_num

/-- Homogeneous Dirichlet boundary values $u(x, 0) = u(x, 1) = 0$ (`\label{eq3_1_3}`). -/
theorem benchmarkSolution_bc_bottom_top (x : ℝ) :
    benchmarkSolution x 0 = 0 ∧ benchmarkSolution x 1 = 0 := by
  unfold benchmarkSolution
  simp

end Papers.arxiv_2501_08006
