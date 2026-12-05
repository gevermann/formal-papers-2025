module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Appelo, Jeffrey W. Banks, William D.
   Henshaw, Donald W. Schwendeman, "An Optimal O(N) Helmholtz Solver for Complex Geometry using
   WaveHoltz and Overset Grids", arXiv:2504.03074, https://arxiv.org/abs/2504.03074. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ArcsinPowerSeries
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2504_03074.Defs

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Pollution Errors, High-Order Dispersion Relations, and PPW Rules of Thumb

Formalization of Section 6 (`pollution.tex`) and Appendix B (`discreteDispersion.tex`) of
`arXiv:2504.03074` under standard Lean axioms: 1D continuous/discrete Helmholtz model solutions
and error decompositions, Theorem 5 (`th:uxxCoeff`), order-$p$ discrete dispersion relations and
asymptotic error, and the $\mathrm{PPW}_p$ rule of thumb (with large-$p$ limit $\pi$ and bounds).
In `pollution.tex` (`eq:polutionHomogErroraMod`), the prefactor printed as $|\cos(b L)|$ is
$|\cos(\kappa b)|$ upon substituting $U_N^f$ and $u^f(b)$ (see `homogErrorA_eq_corrected`).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2504_03074

/-! ### Section 1: 1D Continuous and Discrete Helmholtz Model Problem -/

/-- Particular solution $u^f(x) = \cos(\kappa x) / (k^2 - \kappa^2)$ of
$u'' + k^2 u = \cos(\kappa x)$. -/
noncomputable def modelParticular (k κ x : ℝ) : ℝ := Real.cos (κ * x) / (k ^ 2 - κ ^ 2)
theorem modelParticular_def :
    modelParticular = fun k κ x ↦ Real.cos (κ * x) / (k ^ 2 - κ ^ 2) := by rfl
@[simp] theorem modelParticular_apply (k κ x : ℝ) :
    modelParticular k κ x = Real.cos (κ * x) / (k ^ 2 - κ ^ 2) := by rfl

/-- Homogeneous boundary correction $u^h(x)$ enforcing $u(a) = u(b) = 0$ on $[a, b]$. -/
noncomputable def modelHomogeneous (a b k κ x : ℝ) : ℝ :=
  -modelParticular k κ b * (Real.sin (k * (x - a)) / Real.sin (k * (b - a))) -
    modelParticular k κ a * (Real.sin (k * (b - x)) / Real.sin (k * (b - a)))
theorem modelHomogeneous_def :
    modelHomogeneous = fun a b k κ x ↦
      -modelParticular k κ b * (Real.sin (k * (x - a)) / Real.sin (k * (b - a))) -
        modelParticular k κ a * (Real.sin (k * (b - x)) / Real.sin (k * (b - a))) := by rfl
@[simp] theorem modelHomogeneous_apply (a b k κ x : ℝ) :
    modelHomogeneous a b k κ x =
      -modelParticular k κ b * (Real.sin (k * (x - a)) / Real.sin (k * (b - a))) -
        modelParticular k κ a * (Real.sin (k * (b - x)) / Real.sin (k * (b - a))) := by rfl

/-- Exact solution $u(x) = u^f(x) + u^h(x)$ of the 1D continuous Helmholtz model BVP. -/
noncomputable def modelSolution (a b k κ x : ℝ) : ℝ :=
  modelParticular k κ x + modelHomogeneous a b k κ x
theorem modelSolution_def :
    modelSolution = fun a b k κ x ↦ modelParticular k κ x + modelHomogeneous a b k κ x := by rfl
@[simp] theorem modelSolution_apply (a b k κ x : ℝ) :
    modelSolution a b k κ x = modelParticular k κ x + modelHomogeneous a b k κ x := by rfl

/-- Left Dirichlet boundary condition $u(a) = 0$ for the continuous model solution. -/
theorem modelSolution_left {a b k κ : ℝ} (hsin : Real.sin (k * (b - a)) ≠ 0) :
    modelSolution a b k κ a = 0 := by simp [hsin]

/-- Right Dirichlet boundary condition $u(b) = 0$ for the continuous model solution. -/
theorem modelSolution_right {a b k κ : ℝ} (hsin : Real.sin (k * (b - a)) ≠ 0) :
    modelSolution a b k κ b = 0 := by simp [hsin]

private lemma hasDerivAt_modelSolution (a b k κ x : ℝ) :
    HasDerivAt (modelSolution a b k κ)
      (-(κ * Real.sin (κ * x)) / (k ^ 2 - κ ^ 2) -
        modelParticular k κ b * (k * Real.cos (k * (x - a)) / Real.sin (k * (b - a))) +
        modelParticular k κ a * (k * Real.cos (k * (b - x)) / Real.sin (k * (b - a)))) x := by
  have h1 := ((Real.hasDerivAt_cos (κ * x)).comp x
    ((hasDerivAt_id x).const_mul κ)).div_const (k ^ 2 - κ ^ 2)
  have h2 := ((Real.hasDerivAt_sin (k * (x - a))).comp x
    (((hasDerivAt_id x).sub_const a).const_mul k)).div_const (Real.sin (k * (b - a)))
  have h3 := ((Real.hasDerivAt_sin (k * (b - x))).comp x
    (((hasDerivAt_const x b).sub (hasDerivAt_id x)).const_mul k)).div_const
    (Real.sin (k * (b - a)))
  exact (h1.add ((h2.const_mul (-modelParticular k κ b)).sub
    (h3.const_mul (modelParticular k κ a)))).congr_deriv (by ring)

/-- The continuous model solution satisfies $u''(x) + k^2 u(x) = \cos(\kappa x)$ whenever
$k^2 \neq \kappa^2$. -/
theorem hasDerivAt_deriv_modelSolution {a b k κ : ℝ} (hres : k ^ 2 ≠ κ ^ 2) (x : ℝ) :
    HasDerivAt (deriv (modelSolution a b k κ))
      (Real.cos (κ * x) - k ^ 2 * modelSolution a b k κ x) x := by
  rw [show deriv (modelSolution a b k κ) = fun t ↦
      -(κ * Real.sin (κ * t)) / (k ^ 2 - κ ^ 2) -
        modelParticular k κ b * (k * Real.cos (k * (t - a)) / Real.sin (k * (b - a))) +
        modelParticular k κ a * (k * Real.cos (k * (b - t)) / Real.sin (k * (b - a))) from
    funext fun t ↦ (hasDerivAt_modelSolution a b k κ t).deriv]
  have h1 := (((Real.hasDerivAt_sin (κ * x)).comp x
    ((hasDerivAt_id x).const_mul κ)).const_mul κ).neg.div_const (k ^ 2 - κ ^ 2)
  have h2 := (((Real.hasDerivAt_cos (k * (x - a))).comp x
    (((hasDerivAt_id x).sub_const a).const_mul k)).const_mul k).div_const (Real.sin (k * (b - a)))
  have h3 := (((Real.hasDerivAt_cos (k * (b - x))).comp x
    (((hasDerivAt_const x b).sub (hasDerivAt_id x)).const_mul k)).const_mul k).div_const
    (Real.sin (k * (b - a)))
  refine ((h1.sub (h2.const_mul (modelParticular k κ b))).add
    (h3.const_mul (modelParticular k κ a))).congr_deriv ?_
  simp only [modelSolution_apply, modelHomogeneous_apply, modelParticular_apply]
  field_simp [sub_ne_zero.mpr hres]; ring

/-- Uniform spatial grid node $x_j = a + j \Delta x$. -/
noncomputable def discreteNode (a dx : ℝ) (j : ℤ) : ℝ := a + (j : ℝ) * dx
theorem discreteNode_def : discreteNode = fun (a dx : ℝ) (j : ℤ) ↦ a + (j : ℝ) * dx := by rfl
@[simp] theorem discreteNode_apply (a dx : ℝ) (j : ℤ) :
    discreteNode a dx j = a + (j : ℝ) * dx := by rfl

/-- Discrete forcing wavenumber $\tilde{\kappa} = \sin(\kappa \Delta x / 2) / (\Delta x / 2)$. -/
noncomputable def discreteForcingWavenumber (κ dx : ℝ) : ℝ := Real.sin (κ * dx / 2) / (dx / 2)
theorem discreteForcingWavenumber_def :
    discreteForcingWavenumber = fun κ dx ↦ Real.sin (κ * dx / 2) / (dx / 2) := by rfl
@[simp] theorem discreteForcingWavenumber_apply (κ dx : ℝ) :
    discreteForcingWavenumber κ dx = Real.sin (κ * dx / 2) / (dx / 2) := by rfl

/-- Discrete particular solution $U_j^f = \cos(\kappa x_j) / (k^2 - \tilde{\kappa}^2)$. -/
noncomputable def discreteParticular (k κ dx a : ℝ) (j : ℤ) : ℝ :=
  Real.cos (κ * discreteNode a dx j) / (k ^ 2 - discreteForcingWavenumber κ dx ^ 2)
theorem discreteParticular_def :
    discreteParticular = fun (k κ dx a : ℝ) (j : ℤ) ↦
      Real.cos (κ * discreteNode a dx j) / (k ^ 2 - discreteForcingWavenumber κ dx ^ 2) := by rfl
@[simp] theorem discreteParticular_apply (k κ dx a : ℝ) (j : ℤ) :
    discreteParticular k κ dx a j =
      Real.cos (κ * discreteNode a dx j) / (k ^ 2 - discreteForcingWavenumber κ dx ^ 2) := by rfl

/-- Discrete homogeneous boundary correction $U_j^h$ enforcing $U_0 = U_N = 0$. -/
noncomputable def discreteHomogeneous (a b k κ dx kTilde : ℝ) (N : ℕ) (j : ℤ) : ℝ :=
  -discreteParticular k κ dx a N *
      (Real.sin (kTilde * (discreteNode a dx j - a)) / Real.sin (kTilde * (b - a))) -
    discreteParticular k κ dx a 0 *
      (Real.sin (kTilde * (b - discreteNode a dx j)) / Real.sin (kTilde * (b - a)))
theorem discreteHomogeneous_def :
    discreteHomogeneous = fun (a b k κ dx kTilde : ℝ) (N : ℕ) (j : ℤ) ↦
      -discreteParticular k κ dx a N *
          (Real.sin (kTilde * (discreteNode a dx j - a)) / Real.sin (kTilde * (b - a))) -
        discreteParticular k κ dx a 0 *
          (Real.sin (kTilde * (b - discreteNode a dx j)) / Real.sin (kTilde * (b - a))) := by rfl
@[simp] theorem discreteHomogeneous_apply (a b k κ dx kTilde : ℝ) (N : ℕ) (j : ℤ) :
    discreteHomogeneous a b k κ dx kTilde N j =
      -discreteParticular k κ dx a N *
          (Real.sin (kTilde * (discreteNode a dx j - a)) / Real.sin (kTilde * (b - a))) -
        discreteParticular k κ dx a 0 *
          (Real.sin (kTilde * (b - discreteNode a dx j)) / Real.sin (kTilde * (b - a))) := by rfl

/-- Exact solution $U_j = U_j^f + U_j^h$ of the second-order discrete Helmholtz model problem. -/
noncomputable def discreteModelSolution (a b k κ dx kTilde : ℝ) (N : ℕ) (j : ℤ) : ℝ :=
  discreteParticular k κ dx a j + discreteHomogeneous a b k κ dx kTilde N j
theorem discreteModelSolution_def :
    discreteModelSolution = fun (a b k κ dx kTilde : ℝ) (N : ℕ) (j : ℤ) ↦
      discreteParticular k κ dx a j + discreteHomogeneous a b k κ dx kTilde N j := by rfl
@[simp] theorem discreteModelSolution_apply (a b k κ dx kTilde : ℝ) (N : ℕ) (j : ℤ) :
    discreteModelSolution a b k κ dx kTilde N j =
      discreteParticular k κ dx a j + discreteHomogeneous a b k κ dx kTilde N j := by rfl

/-- Left discrete Dirichlet boundary condition $U_0 = 0$. -/
theorem discreteModelSolution_zero {a b k κ dx kTilde : ℝ} {N : ℕ}
    (hsin : Real.sin (kTilde * (b - a)) ≠ 0) :
    discreteModelSolution a b k κ dx kTilde N 0 = 0 := by simp [hsin]

/-- Right discrete Dirichlet boundary condition $U_N = 0$ for $\Delta x = (b - a) / N$. -/
theorem discreteModelSolution_N {a b k κ dx kTilde : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hdx : dx = (b - a) / (N : ℝ)) (hsin : Real.sin (kTilde * (b - a)) ≠ 0) :
    discreteModelSolution a b k κ dx kTilde N N = 0 := by
  have hxN : discreteNode a dx N = b := by
    rw [discreteNode_apply, hdx]; push_cast
    field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]; ring
  simp only [discreteModelSolution_apply, discreteHomogeneous_apply, hxN, sub_self, mul_zero,
    Real.sin_zero, zero_div, sub_zero, div_self hsin, mul_one, add_neg_cancel]

private lemma cos_eq_one_sub_two_sin_sq_half (θ : ℝ) :
    Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
  have := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this
  linarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- The discrete model solution satisfies $D_+ D_- U_j + k^2 U_j = \cos(\kappa x_j)$ for all
$j \in \mathbb{Z}$. -/
theorem secondOrderDiff_discreteModelSolution_add {a b k κ dx kTilde : ℝ} {N : ℕ}
    (hdx : dx ≠ 0) (hk : Real.sin (kTilde * dx / 2) / (dx / 2) = k)
    (hres : k ^ 2 ≠ discreteForcingWavenumber κ dx ^ 2) (j : ℤ) :
    secondOrderDiff dx (discreteModelSolution a b k κ dx kTilde N) j +
      k ^ 2 * discreteModelSolution a b k κ dx kTilde N j =
      Real.cos (κ * discreteNode a dx j) := by
  have hk_sq : 4 * Real.sin (kTilde * dx / 2) ^ 2 / dx ^ 2 = k ^ 2 := by
    rw [← hk]; field_simp [hdx]; ring
  have hκ_sq : 4 * Real.sin (κ * dx / 2) ^ 2 / dx ^ 2 = discreteForcingWavenumber κ dx ^ 2 := by
    rw [discreteForcingWavenumber_apply]; field_simp [hdx]; ring
  have hcos : ∀ α β : ℝ, secondOrderDiff dx (fun i ↦ Real.cos (α + β * (i : ℝ))) j =
      -(4 * Real.sin (β / 2) ^ 2 / dx ^ 2) * Real.cos (α + β * (j : ℝ)) := fun α β ↦ by
    simp only [secondOrderDiff_apply]
    rw [show α + β * ((j + 1 : ℤ) : ℝ) = (α + β * j) + β by push_cast; ring,
      show α + β * ((j - 1 : ℤ) : ℝ) = (α + β * j) - β by push_cast; ring,
      Real.cos_add, Real.cos_sub, cos_eq_one_sub_two_sin_sq_half β]; ring
  have hsin : ∀ α β : ℝ, secondOrderDiff dx (fun i ↦ Real.sin (α + β * (i : ℝ))) j =
      -(4 * Real.sin (β / 2) ^ 2 / dx ^ 2) * Real.sin (α + β * (j : ℝ)) := fun α β ↦ by
    simp only [secondOrderDiff_apply]
    rw [show α + β * ((j + 1 : ℤ) : ℝ) = (α + β * j) + β by push_cast; ring,
      show α + β * ((j - 1 : ℤ) : ℝ) = (α + β * j) - β by push_cast; ring,
      Real.sin_add, Real.sin_sub, cos_eq_one_sub_two_sin_sq_half β]; ring
  set d := k ^ 2 - discreteForcingWavenumber κ dx ^ 2; set S := Real.sin (kTilde * (b - a))
  have hlin : secondOrderDiff dx (discreteModelSolution a b k κ dx kTilde N) j =
      secondOrderDiff dx (fun i ↦ Real.cos (κ * a + κ * dx * (i : ℝ))) j / d -
      discreteParticular k κ dx a N / S *
        secondOrderDiff dx (fun i ↦ Real.sin (0 + kTilde * dx * (i : ℝ))) j -
      discreteParticular k κ dx a 0 / S *
        secondOrderDiff dx
          (fun i ↦ Real.sin (kTilde * (b - a) + -(kTilde * dx) * (i : ℝ))) j := by
    simp only [secondOrderDiff_apply, discreteModelSolution_apply, discreteHomogeneous_apply]
    rw [discreteParticular_apply (j := j + 1), discreteParticular_apply (j := j),
      discreteParticular_apply (j := j - 1)]
    have heq : ∀ i : ℤ, κ * discreteNode a dx i = κ * a + κ * dx * (i : ℝ) ∧
        kTilde * (discreteNode a dx i - a) = 0 + kTilde * dx * (i : ℝ) ∧
        kTilde * (b - discreteNode a dx i) = kTilde * (b - a) + -(kTilde * dx) * (i : ℝ) :=
      fun i ↦ by rw [discreteNode_apply]; exact ⟨by ring, by ring, by ring⟩
    simp only [(heq (j + 1)).1, (heq (j + 1)).2.1, (heq (j + 1)).2.2, (heq j).1, (heq j).2.1,
      (heq j).2.2, (heq (j - 1)).1, (heq (j - 1)).2.1, (heq (j - 1)).2.2]; ring
  rw [hlin, hcos, hsin, hsin, neg_div, Real.sin_neg, neg_sq, hk_sq, hκ_sq]
  simp only [discreteModelSolution_apply, discreteHomogeneous_apply]
  rw [discreteParticular_apply (j := j), discreteNode_apply,
    show κ * (a + (j : ℝ) * dx) = κ * a + κ * dx * (j : ℝ) by ring,
    show kTilde * (a + (j : ℝ) * dx - a) = 0 + kTilde * dx * (j : ℝ) by ring,
    show kTilde * (b - (a + (j : ℝ) * dx)) = kTilde * (b - a) + -(kTilde * dx) * (j : ℝ) by ring]
  linear_combination Real.cos (κ * a + κ * dx * (j : ℝ)) * (div_self (sub_ne_zero.mpr hres))

/-! ### Scaled relative error decomposition -/

/-- Normalization factor $\mathcal{N} = |k^2 - \kappa^2|^{-1} |\sin(k L)|^{-1}$. -/
noncomputable def pollutionNormScale (k κ L : ℝ) : ℝ :=
  (1 / |k ^ 2 - κ ^ 2|) * (1 / |Real.sin (k * L)|)
theorem pollutionNormScale_def :
    pollutionNormScale = fun k κ L ↦ (1 / |k ^ 2 - κ ^ 2|) * (1 / |Real.sin (k * L)|) := by rfl
@[simp] theorem pollutionNormScale_apply (k κ L : ℝ) :
    pollutionNormScale k κ L = (1 / |k ^ 2 - κ ^ 2|) * (1 / |Real.sin (k * L)|) := by rfl

/-- Discrete-to-continuous homogeneous amplitude ratio $\mathcal{A}$. -/
noncomputable def ampRatio (k κ dx kTilde L : ℝ) : ℝ :=
  ((k ^ 2 - κ ^ 2) / (k ^ 2 - discreteForcingWavenumber κ dx ^ 2)) *
    (Real.sin (k * L) / Real.sin (kTilde * L))
theorem ampRatio_def :
    ampRatio = fun k κ dx kTilde L ↦
      ((k ^ 2 - κ ^ 2) / (k ^ 2 - discreteForcingWavenumber κ dx ^ 2)) *
        (Real.sin (k * L) / Real.sin (kTilde * L)) := by rfl
@[simp] theorem ampRatio_apply (k κ dx kTilde L : ℝ) :
    ampRatio k κ dx kTilde L =
      ((k ^ 2 - κ ^ 2) / (k ^ 2 - discreteForcingWavenumber κ dx ^ 2)) *
        (Real.sin (k * L) / Real.sin (kTilde * L)) := by rfl

/-- Triangle-inequality decomposition $E_j \le E_j^f + E_j^h$ (`eq:errorContributions`). -/
theorem pollutionError_le_add (a b k κ dx kTilde : ℝ) (N : ℕ) (j : ℤ) :
    |discreteModelSolution a b k κ dx kTilde N j - modelSolution a b k κ (discreteNode a dx j)| /
      pollutionNormScale k κ (b - a) ≤
    |discreteParticular k κ dx a j - modelParticular k κ (discreteNode a dx j)| /
      pollutionNormScale k κ (b - a) +
    |discreteHomogeneous a b k κ dx kTilde N j -
      modelHomogeneous a b k κ (discreteNode a dx j)| /
      pollutionNormScale k κ (b - a) := by
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by rw [pollutionNormScale_apply]; positivity)
  simp only [discreteModelSolution_apply, modelSolution_apply]
  exact (abs_add_le _ _).trans_eq' (by congr 1; ring)

/-- Exact simplification of the particular-solution error contribution $E_j^f$. -/
theorem particularError_eq {a b k κ dx : ℝ} (hres : k ^ 2 ≠ κ ^ 2)
    (hresD : k ^ 2 ≠ discreteForcingWavenumber κ dx ^ 2)
    (hsin : Real.sin (k * (b - a)) ≠ 0) (j : ℤ) :
    |discreteParticular k κ dx a j - modelParticular k κ (discreteNode a dx j)| /
      pollutionNormScale k κ (b - a) =
    |Real.sin (k * (b - a))| * |Real.cos (κ * discreteNode a dx j)| *
      |(discreteForcingWavenumber κ dx ^ 2 - κ ^ 2) /
        (k ^ 2 - discreteForcingWavenumber κ dx ^ 2)| := by
  simp only [discreteParticular_apply, modelParticular_apply, pollutionNormScale_apply]
  have h1 : k ^ 2 - κ ^ 2 ≠ 0 := sub_ne_zero.mpr hres
  have h2 : k ^ 2 - discreteForcingWavenumber κ dx ^ 2 ≠ 0 := sub_ne_zero.mpr hresD
  rw [show Real.cos (κ * discreteNode a dx j) / (k ^ 2 - discreteForcingWavenumber κ dx ^ 2) -
        Real.cos (κ * discreteNode a dx j) / (k ^ 2 - κ ^ 2) =
      Real.cos (κ * discreteNode a dx j) * ((discreteForcingWavenumber κ dx ^ 2 - κ ^ 2) /
        ((k ^ 2 - discreteForcingWavenumber κ dx ^ 2) * (k ^ 2 - κ ^ 2))) by
      field_simp [h1, h2]; ring, abs_mul, abs_div, abs_div, abs_mul]
  field_simp [abs_ne_zero.mpr h1, abs_ne_zero.mpr hsin]

/-- Upper bound $E_j^f \le |(\tilde{\kappa}^2 - \kappa^2) / (k^2 - \tilde{\kappa}^2)|$. -/
theorem particularError_le {a b k κ dx : ℝ} (hres : k ^ 2 ≠ κ ^ 2)
    (hresD : k ^ 2 ≠ discreteForcingWavenumber κ dx ^ 2)
    (hsin : Real.sin (k * (b - a)) ≠ 0) (j : ℤ) :
    |discreteParticular k κ dx a j - modelParticular k κ (discreteNode a dx j)| /
      pollutionNormScale k κ (b - a) ≤
    |(discreteForcingWavenumber κ dx ^ 2 - κ ^ 2) /
      (k ^ 2 - discreteForcingWavenumber κ dx ^ 2)| := by
  rw [particularError_eq hres hresD hsin j]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  nlinarith [Real.abs_sin_le_one (k * (b - a)), Real.abs_cos_le_one (κ * discreteNode a dx j),
    abs_nonneg (Real.sin (k * (b - a))), abs_nonneg (Real.cos (κ * discreteNode a dx j))]

/-- Triangle-inequality split $E_j^h \le E_j^a + E_j^b$ (`eq:polutionHomogError`). -/
theorem homogError_le_add (a b k κ dx kTilde : ℝ) (N : ℕ) (j : ℤ) :
    |discreteHomogeneous a b k κ dx kTilde N j -
      modelHomogeneous a b k κ (discreteNode a dx j)| /
      pollutionNormScale k κ (b - a) ≤
    |discreteParticular k κ dx a N *
        (Real.sin (kTilde * (discreteNode a dx j - a)) / Real.sin (kTilde * (b - a))) -
      modelParticular k κ b *
        (Real.sin (k * (discreteNode a dx j - a)) / Real.sin (k * (b - a)))| /
      pollutionNormScale k κ (b - a) +
    |discreteParticular k κ dx a 0 *
        (Real.sin (kTilde * (b - discreteNode a dx j)) / Real.sin (kTilde * (b - a))) -
      modelParticular k κ a *
        (Real.sin (k * (b - discreteNode a dx j)) / Real.sin (k * (b - a)))| /
      pollutionNormScale k κ (b - a) := by
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by rw [pollutionNormScale_apply]; positivity)
  simp only [discreteHomogeneous_apply, modelHomogeneous_apply]
  exact (abs_add_le _ _).trans_eq' (by rw [← abs_neg]; congr 1; ring)

/-- Corrected exact formula and amplitude/phase upper bound for $E_j^a$ (repairing the
$|\cos(b L)|$ misprint in `pollution.tex` to $|\cos(\kappa b)|$). -/
theorem homogErrorA_eq_corrected {a b k κ dx kTilde : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hdx : dx = (b - a) / (N : ℝ))
    (hres : k ^ 2 ≠ κ ^ 2) (hsin : Real.sin (k * (b - a)) ≠ 0) (j : ℤ) :
    |discreteParticular k κ dx a N *
        (Real.sin (kTilde * (discreteNode a dx j - a)) / Real.sin (kTilde * (b - a))) -
      modelParticular k κ b *
        (Real.sin (k * (discreteNode a dx j - a)) / Real.sin (k * (b - a)))| /
      pollutionNormScale k κ (b - a) =
    |Real.cos (κ * b)| *
      |ampRatio k κ dx kTilde (b - a) * Real.sin (kTilde * (discreteNode a dx j - a)) -
        Real.sin (k * (discreteNode a dx j - a))| ∧
    |discreteParticular k κ dx a N *
        (Real.sin (kTilde * (discreteNode a dx j - a)) / Real.sin (kTilde * (b - a))) -
      modelParticular k κ b *
        (Real.sin (k * (discreteNode a dx j - a)) / Real.sin (k * (b - a)))| /
      pollutionNormScale k κ (b - a) ≤
    |Real.cos (κ * b)| *
      (|ampRatio k κ dx kTilde (b - a) - 1| +
        |Real.sin (kTilde * (discreteNode a dx j - a)) -
          Real.sin (k * (discreteNode a dx j - a))|) := by
  have hxN : discreteNode a dx N = b := by
    rw [discreteNode_apply, hdx]; push_cast
    field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]; ring
  have h1 : k ^ 2 - κ ^ 2 ≠ 0 := sub_ne_zero.mpr hres
  set s := Real.sin (kTilde * (discreteNode a dx j - a))
  set t := Real.sin (k * (discreteNode a dx j - a))
  set d := k ^ 2 - discreteForcingWavenumber κ dx ^ 2
  set S := Real.sin (k * (b - a)); set Sd := Real.sin (kTilde * (b - a))
  set c := Real.cos (κ * b); set A := ampRatio k κ dx kTilde (b - a)
  have heq :
      |discreteParticular k κ dx a N * (s / Sd) - modelParticular k κ b * (t / S)| /
        pollutionNormScale k κ (b - a) = |c| * |A * s - t| := by
    simp only [discreteParticular_apply, modelParticular_apply, pollutionNormScale_apply,
      ampRatio_apply, hxN, A]
    rw [show |c / d * (s / Sd) - c / (k ^ 2 - κ ^ 2) * (t / S)| /
          (1 / |k ^ 2 - κ ^ 2| * (1 / |S|)) =
        |(k ^ 2 - κ ^ 2) * S * (c / d * (s / Sd) - c / (k ^ 2 - κ ^ 2) * (t / S))| by
      rw [abs_mul, abs_mul]; field_simp [abs_ne_zero.mpr h1, abs_ne_zero.mpr hsin],
      show (k ^ 2 - κ ^ 2) * S * (c / d * (s / Sd) - c / (k ^ 2 - κ ^ 2) * (t / S)) =
        c * ((k ^ 2 - κ ^ 2) / d * (S / Sd) * s - t) by field_simp [h1, hsin], abs_mul]
  refine ⟨heq, heq.trans_le (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))⟩
  have htri : |A * s - t| ≤ |A - 1| * |s| + |s - t| := by
    rw [← abs_mul]; exact (abs_add_le _ _).trans_eq' (by congr 1; ring)
  nlinarith [Real.abs_sin_le_one (kTilde * (discreteNode a dx j - a)), abs_nonneg (A - 1)]

/-- Phase error Lipschitz bound $|\sin(\tilde{k}(x - a)) - \sin(k(x - a))| \le
|\tilde{k} - k| |x - a| \le |\tilde{k} - k| (b - a)$ for $x \in [a, b]$. -/
theorem phaseError_le_mul_len {a b k kTilde x : ℝ} (hx : x ∈ Set.Icc a b) :
    |Real.sin (kTilde * (x - a)) - Real.sin (k * (x - a))| ≤ |kTilde - k| * |x - a| ∧
      |kTilde - k| * |x - a| ≤ |kTilde - k| * (b - a) := by
  refine ⟨(Real.abs_sin_sub_sin_le _ _).trans_eq (by rw [← sub_mul, abs_mul]),
    mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]

/-! ### Order-2 forcing wavenumber and near-eigenvalue cotangent asymptotics -/

/-- Second-order asymptotic expansion $\tilde{\kappa} = \kappa(1 - (\kappa\Delta x)^2 / 24 +
O((\kappa\Delta x)^4))$ as $\Delta x \to 0$ ($\Delta x \neq 0$, `eq:kandbetaexpansions`). -/
theorem discreteForcingWavenumber_asymptotic (κ : ℝ) :
    (fun dx ↦ discreteForcingWavenumber κ dx - κ * (1 - (κ * dx) ^ 2 / 24)) =O[𝓝[≠] 0]
      (fun dx ↦ dx ^ 4) := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · exact Asymptotics.IsBigO.of_bound 0
      (Eventually.of_forall fun dx ↦ by simp [discreteForcingWavenumber_apply])
  refine Asymptotics.IsBigO.of_bound (|κ| ^ 5 / 1600) ?_
  have hε : 0 < 2 / |κ| := div_pos two_pos (abs_pos.mpr hκ)
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε),
    self_mem_nhdsWithin] with dx hdx_mem hdx_ne
  have hdx_ne' : dx ≠ 0 := hdx_ne
  have hbound := Real.sin_bound (show |κ * dx / 2| ≤ 1 by
    rw [abs_div, abs_mul, abs_two]
    have h2 := mul_lt_mul_of_pos_left (abs_lt.mpr hdx_mem) (abs_pos.mpr hκ)
    rw [mul_div_cancel₀ _ (abs_ne_zero.mpr hκ)] at h2; linarith)
  rw [show |κ * dx / 2| ^ 5 / 100 = |κ| ^ 5 * |dx| ^ 5 / 3200 by
    rw [abs_div, abs_mul, abs_two, div_pow, mul_pow]; norm_num; ring] at hbound
  rw [Real.norm_eq_abs, Real.norm_eq_abs, discreteForcingWavenumber_apply,
    show Real.sin (κ * dx / 2) / (dx / 2) - κ * (1 - (κ * dx) ^ 2 / 24) =
      (Real.sin (κ * dx / 2) - (κ * dx / 2 - (κ * dx / 2) ^ 3 / 6)) / (dx / 2) by
      field_simp [hdx_ne']; ring, abs_div, abs_div, abs_two]
  refine (div_le_div_of_nonneg_right hbound (by positivity)).trans_eq ?_
  rw [abs_pow]; field_simp [(abs_pos.mpr hdx_ne').ne']; ring

private lemma abs_sin_sub_self_le {u : ℝ} (hu : |u| ≤ 1) : |Real.sin u - u| ≤ |u| ^ 3 / 4 := by
  have h1 := Real.sin_bound hu
  have h3 : |Real.sin u - u| ≤ |Real.sin u - (u - u ^ 3 / 6)| + |u| ^ 3 / 6 := by
    have := abs_add_le (Real.sin u - (u - u ^ 3 / 6)) (-(u ^ 3 / 6))
    rw [abs_neg, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at this
    convert this using 2; ring
  have h5 : |u| ^ 5 ≤ |u| ^ 3 := pow_le_pow_of_le_one (abs_nonneg u) hu (by omega)
  linarith [pow_nonneg (abs_nonneg u) 3]

/-- Near-eigenvalue expansion $(k_m + \delta k) L / \tan((k_m + \delta k) L) =
k_m / \delta k + 1 + O(\delta k)$ as $\delta k \to 0$ ($\delta k \neq 0$) for $k_m = m\pi / L$. -/
theorem near_eigenvalue_cot_expansion (m : ℕ) {L : ℝ} (hL : 0 < L) :
    let km : ℝ := (m : ℝ) * Real.pi / L
    (fun dk ↦ (km + dk) * L / Real.tan ((km + dk) * L) - (km / dk + 1)) =O[𝓝[≠] 0]
      (fun dk ↦ dk) := by
  intro km; have hL_ne : L ≠ 0 := ne_of_gt hL
  have hkmL : km * L = (m : ℝ) * Real.pi := by dsimp only [km]; field_simp [hL_ne]
  have hcot_bound : ∀ u : ℝ, u ≠ 0 → |u| ≤ 1 / 2 → |u / Real.tan u - 1| ≤ 4 * |u| ^ 2 :=
    fun u hu_ne hu_le ↦ by
      have hsin_err := abs_sin_sub_self_le (show |u| ≤ 1 by linarith)
      have hsin_lb : |u| / 2 ≤ |Real.sin u| := by
        have := abs_sub_abs_le_abs_sub u (Real.sin u); rw [abs_sub_comm] at this
        nlinarith [abs_nonneg u, sq_nonneg |u|]
      have hcos_err : |Real.cos u - 1| ≤ |u| ^ 2 / 2 := by
        rw [show Real.cos u - 1 = -2 * Real.sin (u / 2) ^ 2 by
          linarith [cos_eq_one_sub_two_sin_sq_half u], abs_mul, abs_neg, abs_two, abs_pow]
        linarith [pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [abs_div, abs_two] using Real.abs_sin_le_abs (x := u / 2)) 2]
      have hnum : |u * Real.cos u - Real.sin u| ≤ |u| ^ 3 := by
        have h1 : |u * Real.cos u - Real.sin u| ≤ |u| * |Real.cos u - 1| + |Real.sin u - u| := by
          rw [← abs_mul]; exact (abs_sub _ _).trans_eq' (by congr 1; ring)
        nlinarith [abs_nonneg u, sq_nonneg |u|]
      have hcos_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [(abs_le.mp hu_le).1, Real.pi_gt_three],
          by linarith [(abs_le.mp hu_le).2, Real.pi_gt_three]⟩
      have hsin_ne : Real.sin u ≠ 0 :=
        abs_pos.mp (lt_of_lt_of_le (half_pos (abs_pos.mpr hu_ne)) hsin_lb)
      rw [show u / Real.tan u - 1 = (u * Real.cos u - Real.sin u) / Real.sin u by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hsin_ne, hcos_pos.ne'], abs_div]
      have hq := div_le_div₀ (by positivity) hnum (half_pos (abs_pos.mpr hu_ne)) hsin_lb
      rw [show |u| ^ 3 / (|u| / 2) = 2 * |u| ^ 2 by field_simp [(abs_pos.mpr hu_ne).ne']] at hq
      nlinarith [sq_nonneg |u|]
  refine Asymptotics.IsBigO.of_bound (4 * (|km| * L ^ 2 + L)) ?_
  have hε : 0 < 1 / (2 * L) := by positivity
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε),
    self_mem_nhdsWithin] with dk hdk_mem hdk_ne
  have hdk_ne' : dk ≠ 0 := hdk_ne; have hdk_pos : 0 < |dk| := abs_pos.mpr hdk_ne'
  have hdkL_le : |dk| * L ≤ 1 / 2 := by
    have h1 := (mul_lt_mul_of_pos_right (abs_lt.mpr hdk_mem) hL).trans_eq
      (by field_simp [hL_ne] : (1 / (2 * L)) * L = 1 / 2); linarith
  have hcot := hcot_bound (dk * L) (mul_ne_zero hdk_ne' hL_ne) (by rwa [abs_mul, abs_of_pos hL])
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    show Real.tan ((km + dk) * L) = Real.tan (dk * L) by
      rw [show (km + dk) * L = dk * L + (m : ℝ) * Real.pi by rw [add_mul, hkmL]; ring,
        Real.tan_add_nat_mul_pi],
    show (km + dk) * L / Real.tan (dk * L) - (km / dk + 1) =
      (km / dk + 1) * (dk * L / Real.tan (dk * L) - 1) by field_simp [hdk_ne', hL_ne], abs_mul]
  rw [abs_mul, abs_of_pos hL] at hcot
  have h1 := mul_le_mul (by simpa [abs_div] using abs_add_le (km / dk) 1 :
    |km / dk + 1| ≤ |km| / |dk| + 1) hcot (abs_nonneg _) (by positivity)
  have h2 : (|km| / |dk| + 1) * (4 * (|dk| * L) ^ 2) =
      4 * |km| * L ^ 2 * |dk| + 4 * L * (|dk| * L) * |dk| := by field_simp [hdk_pos.ne']
  nlinarith [mul_nonneg hL.le hdk_pos.le]

/-! ### Section 2: Theorem 5 — Second-Derivative Coefficients and Infinite-Order Series -/

/-- Factorial representation $b_\mu = 2 (\mu!)^2 / (2\mu + 2)!$ from Theorem 5 (`eq:uxxCoeff`). -/
theorem secondDerivCoeff_eq_factorial (μ : ℕ) :
    secondDerivCoeff μ = 2 * ((μ.factorial : ℝ) ^ 2) / ((2 * μ + 2).factorial : ℝ) := by
  rw [secondDerivCoeff_apply]
  have hcb : (((μ + 1 : ℕ) : ℝ) ^ 2 * ((μ + 1).centralBinom : ℝ)) * (μ.factorial : ℝ) ^ 2 =
      ((2 * μ + 2).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left (μ + 1) zero_lt_two)
    rw [show 2 * (μ + 1) - (μ + 1) = μ + 1 by omega, show 2 * (μ + 1) = 2 * μ + 2 by omega] at h
    have h' : ((μ + 1).centralBinom : ℝ) * ((μ + 1).factorial : ℝ) * ((μ + 1).factorial : ℝ) =
        ((2 * μ + 2).factorial : ℝ) := by exact_mod_cast h
    rw [show ((μ + 1).factorial : ℝ) = ((μ + 1 : ℕ) : ℝ) * (μ.factorial : ℝ) by
      exact_mod_cast Nat.factorial_succ μ] at h'
    linarith
  rw [div_eq_div_iff (mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr
    (Nat.centralBinom_pos _).ne')) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]; linarith

/-- Explicit values of the first five second-derivative coefficients $b_0, \ldots, b_4$. -/
theorem secondDerivCoeff_values :
    secondDerivCoeff 0 = 1 ∧ secondDerivCoeff 1 = 1 / 12 ∧ secondDerivCoeff 2 = 1 / 90 ∧
      secondDerivCoeff 3 = 1 / 560 ∧ secondDerivCoeff 4 = 1 / 3150 := by
  simp only [secondDerivCoeff_eq_factorial]; norm_num [Nat.factorial]

/-- Relation $b_\mu = c_\mu / 4^\mu$ with the Maclaurin coefficients of $\arcsin^2$. -/
theorem secondDerivCoeff_eq_arcsinSqCoeff_div (μ : ℕ) :
    secondDerivCoeff μ = Real.arcsinSqCoeff μ / 4 ^ μ := by
  rw [secondDerivCoeff_apply, Real.arcsinSqCoeff_apply,
    show (2 : ℝ) ^ (2 * μ + 1) = 2 * (4 : ℝ) ^ μ by rw [pow_succ, pow_mul]; norm_num; ring]
  field_simp [(by positivity : (4 : ℝ) ^ μ ≠ 0)]

/-- Normalized Fourier symbol series $\sum_{\mu=0}^{\infty} b_\mu (4 \sin^2(\xi / 2))^{\mu + 1} =
\xi^2$ for $|\xi| \le \pi$ (`eq:xiSeries`). -/
theorem hasSum_secondDerivCoeff_xi_sq {ξ : ℝ} (hξ : |ξ| ≤ Real.pi) :
    HasSum (fun μ : ℕ ↦ secondDerivCoeff μ * (4 * Real.sin (ξ / 2) ^ 2) ^ (μ + 1)) (ξ ^ 2) := by
  have hbase := (Real.hasSum_arcsin_sq (Real.abs_sin_le_one (ξ / 2))).mul_left 4
  rw [Real.arcsin_sin (by linarith [(abs_le.mp hξ).1]) (by linarith [(abs_le.mp hξ).2])] at hbase
  convert hbase using 1
  · ext μ; rw [secondDerivCoeff_eq_arcsinSqCoeff_div, mul_pow, ← pow_mul,
      show (4 : ℝ) ^ (μ + 1) = 4 * (4 : ℝ) ^ μ by rw [pow_succ]; ring]
    field_simp [(by positivity : (4 : ℝ) ^ μ ≠ 0)]; ring
  · ring

/-- Infinite-order discrete Fourier symbol identity (`eq:kTildeSymbolInfiniteOrder`). -/
theorem hasSum_secondDerivCoeff_symbol {k dx : ℝ} (hdx : dx ≠ 0) (hkdx : |k * dx| ≤ Real.pi) :
    HasSum (fun μ : ℕ ↦
      secondDerivCoeff μ * (4 * Real.sin (k * dx / 2) ^ 2) ^ (μ + 1) / dx ^ 2) (k ^ 2) := by
  convert (hasSum_secondDerivCoeff_xi_sq hkdx).div_const (dx ^ 2) using 1
  field_simp [hdx]

/-- Centered second-order divided difference on $\mathbb{C}$-valued functions. -/
noncomputable def complexSecondDiff (h : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  (u (x + h) - 2 * u x + u (x - h)) / (h : ℂ) ^ 2
theorem complexSecondDiff_def :
    complexSecondDiff =
      fun (h : ℝ) (u : ℝ → ℂ) (x : ℝ) ↦ (u (x + h) - 2 * u x + u (x - h)) / (h : ℂ) ^ 2 := by rfl
@[simp] theorem complexSecondDiff_apply (h : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    complexSecondDiff h u x = (u (x + h) - 2 * u x + u (x - h)) / (h : ℂ) ^ 2 := by rfl

private lemma complexSecondDiff_planeWave (k dx x : ℝ) :
    complexSecondDiff dx (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) x =
      (-((4 * Real.sin (k * dx / 2) ^ 2 / dx ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  set E := Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  set w : ℂ := ((k * dx : ℝ) : ℂ) * Complex.I
  rw [complexSecondDiff_apply,
    show Complex.exp (Complex.I * (k : ℂ) * ((x + dx : ℝ) : ℂ)) = E * Complex.exp w by
      rw [← Complex.exp_add]; congr 1; dsimp only [w]; push_cast; ring,
    show Complex.exp (Complex.I * (k : ℂ) * ((x - dx : ℝ) : ℂ)) = E * Complex.exp (-w) by
      rw [← Complex.exp_add]; congr 1; dsimp only [w]; push_cast; ring,
    show E * Complex.exp w - 2 * E + E * Complex.exp (-w) =
      E * ((Complex.exp w + Complex.exp (-w)) - 2) by ring,
    show Complex.exp w + Complex.exp (-w) = 2 * (Real.cos (k * dx) : ℂ) by
      dsimp only [w]; rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
        Complex.sin_neg, Complex.ofReal_cos]; ring,
    cos_eq_one_sub_two_sin_sq_half (k * dx)]
  push_cast; ring

/-- Iterated operator $(-\Delta x^2 D_+ D_-)^\mu D_+ D_-$ on $e^{i k x}$ and infinite-order
series convergence to $-k^2 e^{i k x}$ (`eq:SecondDerivExpansion`). -/
theorem iteratedSecondDiff_planeWave {k dx : ℝ} (hdx : dx ≠ 0) (hkdx : |k * dx| ≤ Real.pi)
    (x : ℝ) :
    (∀ μ : ℕ,
      ((fun v : ℝ → ℂ ↦ fun t : ℝ ↦ -((dx : ℂ) ^ 2) * complexSecondDiff dx v t)^[μ]
        (complexSecondDiff dx (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))))) x =
      -((1 / (dx : ℂ) ^ 2) * ((4 * Real.sin (k * dx / 2) ^ 2 : ℝ) : ℂ) ^ (μ + 1) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))) ∧
    HasSum (fun μ : ℕ ↦
      (secondDerivCoeff μ : ℂ) *
        ((fun v : ℝ → ℂ ↦ fun t : ℝ ↦ -((dx : ℂ) ^ 2) * complexSecondDiff dx v t)^[μ]
          (complexSecondDiff dx (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))))) x)
      (-((k : ℂ) ^ 2) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
  have hdx_c : (dx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdx
  set s : ℂ := ((4 * Real.sin (k * dx / 2) ^ 2 : ℝ) : ℂ)
  set e : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))
  have hiter : ∀ μ : ℕ,
      ((fun v : ℝ → ℂ ↦ fun t : ℝ ↦ -((dx : ℂ) ^ 2) * complexSecondDiff dx v t)^[μ]
        (complexSecondDiff dx e)) = fun t : ℝ ↦ -((1 / (dx : ℂ) ^ 2) * s ^ (μ + 1) * e t) :=
    fun μ ↦ by
      induction μ with
      | zero => ext t; rw [Function.iterate_zero_apply, complexSecondDiff_planeWave]
                dsimp only [s, e]; push_cast; ring
      | succ μ ih =>
        rw [Function.iterate_succ_apply', ih]; ext t
        rw [show complexSecondDiff dx (fun r ↦ -((1 / (dx : ℂ) ^ 2) * s ^ (μ + 1) * e r)) t =
            -((1 / (dx : ℂ) ^ 2) * s ^ (μ + 1)) * complexSecondDiff dx e t by
          simp only [complexSecondDiff_apply]; ring, complexSecondDiff_planeWave]
        dsimp only [s, e]; push_cast; field_simp [hdx_c]; ring
  refine ⟨fun μ ↦ congr_fun (hiter μ) x, ?_⟩
  convert ((hasSum_secondDerivCoeff_symbol hdx hkdx).map
    Complex.ofRealHom.toAddMonoidHom Complex.continuous_ofReal).mul_right (-e x) using 1
  · ext μ; simp only [congr_fun (hiter μ) x, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, Complex.ofRealHom_eq_coe]
    dsimp only [s, e]; push_cast; ring
  · simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, Complex.ofRealHom_eq_coe]
    push_cast; ring

/-- Uniqueness part of Theorem 5 (`th:uxxCoeff`). -/
theorem secondDerivCoeff_unique {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ ξ, |ξ| < δ →
      HasSum (fun μ : ℕ ↦ a μ * (4 * Real.sin (ξ / 2) ^ 2) ^ (μ + 1)) (ξ ^ 2)) :
    ∀ μ, a μ = secondDerivCoeff μ := by
  let θ₀ : ℝ := min (δ / 2) (Real.pi / 4)
  have hθ₀_pos : 0 < θ₀ := lt_min (half_pos hδ) (by positivity)
  have hθ₀_lt : θ₀ < Real.pi / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hδ'_pos : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith [Real.pi_pos])
  have hδ'_lt : Real.sin θ₀ < 1 := Real.sin_pi_div_two ▸ Real.strictMonoOn_sin
    ⟨by linarith [Real.pi_pos], le_of_lt hθ₀_lt⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ₀_lt
  have huniq : ∀ n, 4 ^ n * a n = Real.arcsinSqCoeff n := by
    refine Real.arcsinSqCoeff_unique hδ'_pos fun x hx ↦ ?_
    have hx_lt1 : |x| < 1 := lt_trans hx hδ'_lt
    have habs_asin : |Real.arcsin x| = Real.arcsin |x| := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.arcsin_nonneg.mpr h)]
      · rw [abs_of_nonpos h, Real.arcsin_neg, abs_of_nonpos (Real.arcsin_nonpos.mpr h)]
    have hasin_lt : |Real.arcsin x| < θ₀ := by
      rw [habs_asin, ← Real.arcsin_sin (by linarith [Real.pi_pos]) (le_of_lt hθ₀_lt)]
      exact Real.strictMonoOn_arcsin ⟨by linarith [abs_nonneg x], le_of_lt hx_lt1⟩
        ⟨by linarith, le_of_lt hδ'_lt⟩ hx
    have hsum := (ha (2 * Real.arcsin x) (by
      rw [abs_mul, abs_two]; linarith [lt_of_lt_of_le hasin_lt (min_le_left _ _)])).div_const 4
    rw [show Real.sin (2 * Real.arcsin x / 2) = x by
      rw [mul_div_cancel_left₀ _ two_ne_zero]
      exact Real.sin_arcsin (by linarith [(abs_lt.mp hx_lt1).1])
        (by linarith [(abs_lt.mp hx_lt1).2])] at hsum
    convert hsum using 1
    · ext n; rw [mul_pow, ← pow_mul,
        show (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n by rw [pow_succ]; ring]; ring
    · ring
  intro μ; rw [secondDerivCoeff_eq_arcsinSqCoeff_div, ← huniq μ]
  field_simp [(by positivity : (4 : ℝ) ^ μ ≠ 0)]

/-! ### Section 3: Order-$p$ Discrete Dispersion Relation and Asymptotic Error -/

/-- The truncated order-$2m$ Fourier symbol $P_m(\theta)$ is strictly increasing on $[0, \pi]$
for every $m \ge 1$. -/
theorem strictMonoOn_highOrderSecondDiffSymbol {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (highOrderSecondDiffSymbol m) (Set.Icc 0 Real.pi) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt; simp only [highOrderSecondDiffSymbol_apply]
  have hs_lt : 4 * Real.sin (θ₁ / 2) ^ 2 < 4 * Real.sin (θ₂ / 2) ^ 2 := by
    have hsin_lt : Real.sin (θ₁ / 2) < Real.sin (θ₂ / 2) :=
      Real.strictMonoOn_sin ⟨by linarith [hθ₁.1, Real.pi_pos], by linarith [hθ₁.2]⟩
        ⟨by linarith [hθ₂.1, Real.pi_pos], by linarith [hθ₂.2]⟩ (by linarith)
    have hsin_nn : 0 ≤ Real.sin (θ₁ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ₁.1]) (by linarith [hθ₁.2, Real.pi_pos])
    nlinarith
  refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun μ _ ↦
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_lt (by positivity) (Nat.succ_ne_zero μ))
      (secondDerivCoeff_pos μ)

/-- Remainder series $\theta^2 - P_m(\theta) = \sum_{j=0}^{\infty} b_{j+m}
(4 \sin^2(\theta / 2))^{j + m + 1}$ for $|\theta| \le \pi$. -/
theorem sq_sub_highOrderSecondDiffSymbol_hasSum (m : ℕ) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    HasSum (fun j : ℕ ↦ secondDerivCoeff (j + m) * (4 * Real.sin (θ / 2) ^ 2) ^ (j + m + 1))
      (θ ^ 2 - highOrderSecondDiffSymbol m θ) := by
  have h := hasSum_secondDerivCoeff_xi_sq hθ
  have hsplit := h.tsum_eq ▸ h.summable.sum_add_tsum_nat_add m
  rw [show θ ^ 2 - highOrderSecondDiffSymbol m θ =
      ∑' j : ℕ, secondDerivCoeff (j + m) * (4 * Real.sin (θ / 2) ^ 2) ^ (j + m + 1) by
    rw [highOrderSecondDiffSymbol_apply]; linarith]
  exact (h.summable.comp_injective (add_left_injective m)).hasSum

/-- On $[0, \pi]$, the truncated Fourier symbol satisfies $P_m(\theta) \le \theta^2$, with strict
inequality on $(0, \pi]$. -/
theorem highOrderSecondDiffSymbol_le_sq (m : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    highOrderSecondDiffSymbol m θ ≤ θ ^ 2 ∧ (0 < θ → highOrderSecondDiffSymbol m θ < θ ^ 2) := by
  have hrem := sq_sub_highOrderSecondDiffSymbol_hasSum m
    (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
  have hnn : ∀ j, 0 ≤ secondDerivCoeff (j + m) * (4 * Real.sin (θ / 2) ^ 2) ^ (j + m + 1) :=
    fun j ↦ mul_nonneg (secondDerivCoeff_pos _).le (by positivity)
  refine ⟨sub_nonneg.mp (hrem.nonneg hnn), fun hpos ↦ ?_⟩
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hpos) (by linarith [hθ.2, Real.pi_pos])
  have h0_le := hrem.tsum_eq ▸ hrem.summable.le_tsum 0 fun j _ ↦ hnn j
  linarith [mul_pos (secondDerivCoeff_pos (0 + m))
    (pow_pos (mul_pos four_pos (sq_pos_of_pos hsin_pos)) (0 + m + 1))]

/-- Existence and uniqueness of the discrete wavenumber $\tilde{k} \in [0, \pi / \Delta x]$
solving $P_m(\tilde{k} \Delta x) / \Delta x^2 = k^2$. -/
theorem existsUnique_discreteWavenumber {m : ℕ} (hm : 1 ≤ m) {dx k : ℝ} (hdx : 0 < dx)
    (hk : 0 ≤ k) (hbound : (k * dx) ^ 2 ≤ highOrderSecondDiffSymbol m Real.pi) :
    ∃! kTilde, kTilde ∈ Set.Icc 0 (Real.pi / dx) ∧
      highOrderSecondDiffSymbol m (kTilde * dx) / dx ^ 2 = k ^ 2 := by
  have h0 : highOrderSecondDiffSymbol m 0 = 0 := by
    rw [highOrderSecondDiffSymbol_apply]; exact Finset.sum_eq_zero fun μ _ ↦ by simp
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc Real.pi_pos.le
    (by rw [highOrderSecondDiffSymbol_def]; fun_prop)
    ⟨by rw [h0]; exact pow_nonneg (mul_nonneg hk hdx.le) 2, hbound⟩
  refine ⟨θ / dx,
    ⟨⟨div_nonneg hθ_mem.1 hdx.le, div_le_div_of_nonneg_right hθ_mem.2 hdx.le⟩,
      by rw [div_mul_cancel₀ _ hdx.ne', hθ_eq]; field_simp [hdx.ne']⟩, ?_⟩
  rintro k₁ ⟨hk₁_mem, hk₁_eq⟩
  exact (eq_div_iff hdx.ne').mpr ((strictMonoOn_highOrderSecondDiffSymbol hm).injOn
    ⟨mul_nonneg hk₁_mem.1 hdx.le, (le_div_iff₀ hdx).mp hk₁_mem.2⟩ hθ_mem
    (by rw [hθ_eq, mul_pow, ← hk₁_eq]; field_simp [hdx.ne']))

private lemma pow_sub_pow_le {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b ≤ a) (haM : a ≤ M)
    (n : ℕ) : a ^ (n + 1) - b ^ (n + 1) ≤ ((n + 1 : ℕ) : ℝ) * M ^ n * (a - b) := by
  have hM : 0 ≤ M := ha.trans haM
  rw [show a ^ (n + 1) - b ^ (n + 1) = (∑ i ∈ Finset.range (n + 1), a ^ i * b ^ (n - i)) * (a - b)
    by simpa [Nat.add_sub_cancel] using (geom_sum₂_mul a b (n + 1)).symm]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hab)
  have hsum : ∑ i ∈ Finset.range (n + 1), a ^ i * b ^ (n - i) ≤
      ∑ i ∈ Finset.range (n + 1), M ^ i * M ^ (n - i) := Finset.sum_le_sum fun i _ ↦
    mul_le_mul (pow_le_pow_left₀ ha haM _) (pow_le_pow_left₀ hb (hab.trans haM) _)
      (by positivity) (by positivity)
  refine hsum.trans_eq (Eq.trans (Finset.sum_congr rfl fun i hi ↦ ?_)
    (show ∑ _ ∈ Finset.range (n + 1), M ^ n = ((n + 1 : ℕ) : ℝ) * M ^ n by simp))
  rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- Asymptotic expansion $\theta^2 - P_m(\theta) = b_m \theta^{2m+2} + O(\theta^{2m+4})$ as
$\theta \to 0$. -/
theorem sq_sub_highOrderSecondDiffSymbol_asymptotic (m : ℕ) :
    (fun θ ↦ (θ ^ 2 - highOrderSecondDiffSymbol m θ) - secondDerivCoeff m * θ ^ (2 * m + 2))
      =O[𝓝 0] (fun θ ↦ θ ^ (2 * m + 4)) := by
  have hsum_b : Summable secondDerivCoeff :=
    Real.summable_arcsinSqCoeff.of_nonneg_of_le (fun μ ↦ (secondDerivCoeff_pos μ).le) fun μ ↦ by
      rw [secondDerivCoeff_eq_arcsinSqCoeff_div]
      exact div_le_self (Real.arcsinSqCoeff_pos μ).le (one_le_pow₀ (by norm_num))
  set b := secondDerivCoeff m
  set C : ℝ := b * ((m + 1 : ℕ) : ℝ) + ∑' n : ℕ, secondDerivCoeff n
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr one_pos) one_pos] with θ hθ_mem
  have hθ1 : |θ| ≤ 1 := le_of_lt (abs_lt.mpr hθ_mem)
  set s := 4 * Real.sin (θ / 2) ^ 2; have hs_nn : 0 ≤ s := by positivity
  have hsin_le : |Real.sin (θ / 2)| ≤ |θ| / 2 := by
    simpa [abs_div, abs_two] using Real.abs_sin_le_abs (x := θ / 2)
  have hs_le : s ≤ θ ^ 2 := by
    dsimp only [s]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) hsin_le 2, sq_abs (Real.sin (θ / 2)), sq_abs θ]
  have hdiff_s : θ ^ 2 - s ≤ θ ^ 4 := by
    have herr := abs_sin_sub_self_le (show |θ / 2| ≤ 1 by rw [abs_div, abs_two]; linarith)
    rw [abs_div, abs_two, div_pow] at herr; norm_num at herr
    have hda : |θ| - 2 * |Real.sin (θ / 2)| ≤ |θ| ^ 3 / 2 := by
      have := abs_sub_abs_le_abs_sub (θ / 2) (Real.sin (θ / 2))
      rw [abs_div, abs_two, abs_sub_comm] at this; linarith
    have hmul := mul_le_mul hda (by linarith : |θ| + 2 * |Real.sin (θ / 2)| ≤ 2 * |θ|)
      (by positivity) (by positivity)
    rw [show θ ^ 2 - s = (|θ| - 2 * |Real.sin (θ / 2)|) * (|θ| + 2 * |Real.sin (θ / 2)|) by
      dsimp only [s]; nlinarith [sq_abs θ, sq_abs (Real.sin (θ / 2))],
      show θ ^ 4 = |θ| ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
    linarith [show |θ| ^ 3 / 2 * (2 * |θ|) = |θ| ^ 4 by ring]
  have hpow_diff : (θ ^ 2) ^ (m + 1) - s ^ (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * θ ^ (2 * m + 4) := by
    have h := (pow_sub_pow_le (sq_nonneg θ) hs_nn hs_le le_rfl m).trans
      (mul_le_mul_of_nonneg_left hdiff_s (by positivity))
    rwa [show ((m + 1 : ℕ) : ℝ) * (θ ^ 2) ^ m * θ ^ 4 = ((m + 1 : ℕ) : ℝ) * θ ^ (2 * m + 4) by
      rw [← pow_mul]; ring] at h
  have hθ_pow_nn : 0 ≤ θ ^ (2 * m + 4) := by
    rw [show 2 * m + 4 = 2 * (m + 2) by omega, pow_mul]; positivity
  have hrem := sq_sub_highOrderSecondDiffSymbol_hasSum (m + 1)
    (hθ1.trans (by linarith [Real.pi_gt_three]))
  set tail := θ ^ 2 - highOrderSecondDiffSymbol (m + 1) θ
  have htail_nn : 0 ≤ tail :=
    hrem.nonneg fun j ↦ mul_nonneg (secondDerivCoeff_pos _).le (by positivity)
  have htail_le : tail ≤ (∑' n : ℕ, secondDerivCoeff n) * θ ^ (2 * m + 4) := by
    have hle1 : tail ≤ (∑' j : ℕ, secondDerivCoeff (j + (m + 1))) * θ ^ (2 * m + 4) := by
      rw [← hrem.tsum_eq, ← tsum_mul_right]
      refine hrem.summable.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_left ?_
        (secondDerivCoeff_pos _).le) ((hsum_b.comp_injective (add_left_injective _)).mul_right _)
      have hs1 : s ≤ 1 := hs_le.trans (by nlinarith [sq_abs θ, abs_nonneg θ])
      calc s ^ (j + (m + 1) + 1) = s ^ (m + 2) * s ^ j := by rw [← pow_add]; congr 1; omega
        _ ≤ (θ ^ 2) ^ (m + 2) * 1 := mul_le_mul (pow_le_pow_left₀ hs_nn hs_le _)
            (pow_le_one₀ hs_nn hs1) (by positivity) (by positivity)
        _ = θ ^ (2 * m + 4) := by rw [mul_one, ← pow_mul, show 2 * (m + 2) = 2 * m + 4 by omega]
    have hsp := hsum_b.sum_add_tsum_nat_add (m + 1)
    exact hle1.trans (mul_le_mul_of_nonneg_right (by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range (m + 1)) ↦
        (secondDerivCoeff_pos i).le]) hθ_pow_nn)
  have hsucc : highOrderSecondDiffSymbol (m + 1) θ =
      highOrderSecondDiffSymbol m θ + b * s ^ (m + 1) := by
    rw [highOrderSecondDiffSymbol_apply, Finset.sum_range_succ, ← highOrderSecondDiffSymbol_apply]
  have h1_nn : 0 ≤ b * ((θ ^ 2) ^ (m + 1) - s ^ (m + 1)) :=
    mul_nonneg (secondDerivCoeff_pos m).le (sub_nonneg.mpr (pow_le_pow_left₀ hs_nn hs_le _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hθ_pow_nn,
    show θ ^ 2 - highOrderSecondDiffSymbol m θ - b * θ ^ (2 * m + 2) =
      tail - b * ((θ ^ 2) ^ (m + 1) - s ^ (m + 1)) by
      dsimp only [tail]; rw [hsucc, show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; ring]
  have hm_le := mul_le_mul_of_nonneg_left hpow_diff (secondDerivCoeff_pos m).le
  dsimp only [C]; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Order-$p$ ($p = 2m$) discrete dispersion error asymptotic (`eq:kErrorOrderp`):
$\tilde{k} = k(1 + \frac{1}{2} b_m (k\Delta x)^{2m} + O((k\Delta x)^{2m+2}))$ as
$\Delta x \to 0^+$. -/
theorem order_p_discreteWavenumber_asymptotic {m : ℕ} (hm : 1 ≤ m) {k : ℝ} (hk : 0 < k)
    {kTilde : ℝ → ℝ}
    (hkTilde : ∀ᶠ dx in 𝓝[>] 0, kTilde dx * dx ∈ Set.Icc 0 Real.pi ∧
      highOrderSecondDiffSymbol m (kTilde dx * dx) / dx ^ 2 = k ^ 2) :
    (fun dx ↦ kTilde dx - k * (1 + (1 / 2) * secondDerivCoeff m * (k * dx) ^ (2 * m)))
      =O[𝓝[>] 0] (fun dx ↦ (k * dx) ^ (2 * m + 2)) := by
  set b := secondDerivCoeff m; have hbm : 0 < b := secondDerivCoeff_pos m
  have hk_bounds : ∀ᶠ dx in 𝓝[>] 0, k ≤ kTilde dx ∧ kTilde dx ≤ 2 * k := by
    filter_upwards [hkTilde, self_mem_nhdsWithin] with dx ⟨hθ_mem, hdisp⟩ hdx_pos
    have hdx_pos' : 0 < dx := hdx_pos
    have hP_eq : highOrderSecondDiffSymbol m (kTilde dx * dx) = (k * dx) ^ 2 := by
      rw [mul_pow, ← hdisp]; field_simp [hdx_pos'.ne']
    have hlow : k * dx ≤ kTilde dx * dx :=
      le_of_sq_le_sq (hP_eq ▸ (highOrderSecondDiffSymbol_le_sq m hθ_mem).1) hθ_mem.1
    have h0_le : 4 * Real.sin (kTilde dx * dx / 2) ^ 2 ≤ (k * dx) ^ 2 := by
      rw [← hP_eq, highOrderSecondDiffSymbol_apply]
      have hle := Finset.single_le_sum (f := fun μ ↦ secondDerivCoeff μ *
        (4 * Real.sin (kTilde dx * dx / 2) ^ 2) ^ (μ + 1))
        (fun μ _ ↦ mul_nonneg (secondDerivCoeff_pos μ).le (by positivity))
        (Finset.mem_range.mpr (by omega : 0 < m))
      rwa [zero_add, pow_one, secondDerivCoeff_values.1, one_mul] at hle
    have hjordan := Real.mul_le_sin (by linarith [hθ_mem.1] : 0 ≤ kTilde dx * dx / 2)
      (by linarith [hθ_mem.2])
    have hsin_le : 2 * Real.sin (kTilde dx * dx / 2) ≤ k * dx :=
      le_of_sq_le_sq (by linarith) (mul_nonneg hk.le hdx_pos'.le)
    have h2 := mul_le_mul_of_nonneg_left
      (by linarith : (2 / Real.pi) * (kTilde dx * dx) ≤ k * dx)
      (div_nonneg Real.pi_pos.le zero_le_two)
    rw [show Real.pi / 2 * (2 / Real.pi * (kTilde dx * dx)) = kTilde dx * dx by
      field_simp [Real.pi_ne_zero]] at h2
    exact ⟨le_of_mul_le_mul_right hlow hdx_pos', le_of_mul_le_mul_right
      (by nlinarith [Real.pi_lt_four, mul_nonneg hk.le hdx_pos'.le]) hdx_pos'⟩
  have hθ_tendsto : Tendsto (fun dx ↦ kTilde dx * dx) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (hkTilde.mono fun _ h ↦ h.1.1)
      (by filter_upwards [hk_bounds, self_mem_nhdsWithin] with dx h hdx
          exact mul_le_mul_of_nonneg_right h.2 (le_of_lt hdx))
      ((by simpa only [mul_zero, id_eq] using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (2 * k) :
        Tendsto (fun dx ↦ 2 * k * dx) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
  obtain ⟨C, hC_ev⟩ :=
    ((sq_sub_highOrderSecondDiffSymbol_asymptotic m).comp_tendsto hθ_tendsto).bound
  set C₀ : ℝ := max C 0
  set K₁ : ℝ := (b * (2 * k) ^ (2 * m + 2) + C₀ * (2 * k) ^ (2 * m + 4)) / (2 * k)
  set M : ℝ := b * (((2 * m + 2 : ℕ) : ℝ) * (2 * k) ^ (2 * m + 1) * K₁) +
    K₁ * ((1 / 2) * b * k ^ (2 * m + 1)) + C₀ * (2 * k) ^ (2 * m + 4)
  refine Asymptotics.IsBigO.of_bound (M / (2 * k * k ^ (2 * m + 2))) ?_
  filter_upwards [hkTilde, hk_bounds, hC_ev,
    Filter.Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) fun _ ↦ le_of_lt,
    self_mem_nhdsWithin] with dx ⟨_, hdisp⟩ ⟨hk_lo, hk_hi⟩ hR_bd hdx_le1 hdx_pos
  have hdx_pos' : 0 < dx := hdx_pos; have hkT_nn : 0 ≤ kTilde dx := le_trans hk.le hk_lo
  set θ := kTilde dx * dx
  set R := (θ ^ 2 - highOrderSecondDiffSymbol m θ) - b * θ ^ (2 * m + 2)
  have hR_div : |R / dx ^ 2| ≤ C₀ * (2 * k) ^ (2 * m + 4) * dx ^ (2 * m + 2) := by
    have hpow : |θ ^ (2 * m + 4)| ≤ (2 * k) ^ (2 * m + 4) * dx ^ (2 * m + 4) := by
      rw [abs_pow, abs_of_nonneg (mul_nonneg hkT_nn hdx_pos'.le), ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hkT_nn hdx_pos'.le)
        (mul_le_mul_of_nonneg_right hk_hi hdx_pos'.le) _
    have hR_abs : |R| ≤ C₀ * (2 * k) ^ (2 * m + 4) * dx ^ (2 * m + 4) := by
      have h1 : |R| ≤ C * |θ ^ (2 * m + 4)| := by simpa [Function.comp_def, R, θ, b] using hR_bd
      linarith [(h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg _))).trans
        (mul_le_mul_of_nonneg_left hpow (le_max_right C 0))]
    rw [abs_div, abs_of_pos (pow_pos hdx_pos' 2)]
    refine (div_le_div_of_nonneg_right hR_abs (by positivity)).trans_eq ?_
    rw [show dx ^ (2 * m + 4) = dx ^ (2 * m + 2) * dx ^ 2 by rw [← pow_add]]
    field_simp [hdx_pos'.ne']
  have hsq_eq :
      kTilde dx ^ 2 - k ^ 2 = b * kTilde dx ^ (2 * m + 2) * dx ^ (2 * m) + R / dx ^ 2 := by
    rw [show R = θ ^ 2 - k ^ 2 * dx ^ 2 - b * θ ^ (2 * m + 2) by
      dsimp only [R]; rw [show highOrderSecondDiffSymbol m θ = k ^ 2 * dx ^ 2 by
        rw [← hdisp]; field_simp [hdx_pos'.ne']]]
    dsimp only [θ]; rw [mul_pow, mul_pow,
      show dx ^ (2 * m + 2) = dx ^ (2 * m) * dx ^ 2 by rw [← pow_add]]
    field_simp [hdx_pos'.ne']; ring
  have hd_bd : kTilde dx - k ≤ K₁ * dx ^ (2 * m) := by
    have h1 : b * kTilde dx ^ (2 * m + 2) * dx ^ (2 * m) ≤
        b * (2 * k) ^ (2 * m + 2) * dx ^ (2 * m) := by
      have := pow_le_pow_left₀ hkT_nn hk_hi (2 * m + 2); gcongr
    have h2 := (le_abs_self (R / dx ^ 2)).trans (hR_div.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hdx_pos'.le hdx_le1 (by omega : 2 * m ≤ 2 * m + 2)) (by positivity)))
    simpa [mul_div_right_comm, K₁] using (le_div_iff₀ (by positivity : 0 < 2 * k)).mpr
      (by nlinarith [sub_nonneg.mpr hk_lo] : (kTilde dx - k) * (2 * k) ≤
        (b * (2 * k) ^ (2 * m + 2) + C₀ * (2 * k) ^ (2 * m + 4)) * dx ^ (2 * m))
  have h4m_le : dx ^ (2 * m) * dx ^ (2 * m) ≤ dx ^ (2 * m + 2) := by
    rw [← pow_add]; exact pow_le_pow_of_le_one hdx_pos'.le hdx_le1 (by omega)
  have hK1_nn : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  set err := kTilde dx - k * (1 + (1 / 2) * b * (k * dx) ^ (2 * m))
  set t1 := b * (kTilde dx ^ (2 * m + 2) - k ^ (2 * m + 2)) * dx ^ (2 * m)
  set t2 := (kTilde dx - k) * ((1 / 2) * b * k ^ (2 * m + 1) * dx ^ (2 * m))
  have hprod : (kTilde dx + k) * err = t1 - t2 + R / dx ^ 2 := by
    dsimp only [err, t1, t2]
    rw [show (kTilde dx + k) * (kTilde dx - k * (1 + (1 / 2) * b * (k * dx) ^ (2 * m))) =
      (kTilde dx ^ 2 - k ^ 2) - (2 * k + (kTilde dx - k)) *
        ((1 / 2) * b * k * (k * dx) ^ (2 * m)) by ring, hsq_eq, mul_pow]; ring
  have ht1 : |t1| ≤
      b * (((2 * m + 2 : ℕ) : ℝ) * (2 * k) ^ (2 * m + 1) * K₁) * dx ^ (2 * m + 2) := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hbm.le
      (sub_nonneg.mpr (pow_le_pow_left₀ hk.le hk_lo _))) (by positivity))]
    have h1 := (pow_sub_pow_le hkT_nn hk.le hk_lo hk_hi (2 * m + 1)).trans
      (mul_le_mul_of_nonneg_left hd_bd (by positivity))
    have h2 : t1 ≤ b * (((2 * m + 2 : ℕ) : ℝ) * (2 * k) ^ (2 * m + 1) * (K₁ * dx ^ (2 * m))) *
        dx ^ (2 * m) := by dsimp only [t1]; gcongr
    linarith [mul_le_mul_of_nonneg_left h4m_le
      (by positivity : 0 ≤ b * (((2 * m + 2 : ℕ) : ℝ) * (2 * k) ^ (2 * m + 1) * K₁))]
  have ht2 : |t2| ≤ K₁ * ((1 / 2) * b * k ^ (2 * m + 1)) * dx ^ (2 * m + 2) := by
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hk_lo) (by positivity))]
    linarith [mul_le_mul_of_nonneg_right hd_bd
        (by positivity : 0 ≤ (1 / 2) * b * k ^ (2 * m + 1) * dx ^ (2 * m)),
      mul_le_mul_of_nonneg_left h4m_le (by positivity : 0 ≤ K₁ * ((1 / 2) * b * k ^ (2 * m + 1)))]
  have hprod_abs : |err| * (2 * k) ≤ M * dx ^ (2 * m + 2) := by
    have h1 : (2 * k) * |err| ≤ |(kTilde dx + k) * err| := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < kTilde dx + k)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h2 := hprod ▸ (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    dsimp only [M]; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos (mul_pos hk hdx_pos') _), mul_pow]
  exact ((le_div_iff₀ (by positivity : 0 < 2 * k)).mpr hprod_abs).trans_eq
    (by field_simp [hk.ne'])

/-- Order-2 discrete dispersion expansion (`eq:kandbetaexpansions`) for `explicitAdjustedEig`:
$\tilde{k} = k(1 + (k\Delta x)^2 / 24 + O((k\Delta x)^4))$ as $\Delta x \to 0$
($\Delta x \neq 0$), obtained from `order_p_discreteWavenumber_asymptotic` at $m = 1$. -/
theorem order2_discreteWavenumber_asymptotic (k : ℝ) :
    (fun dx ↦ explicitAdjustedEig dx k - k * (1 + (k * dx) ^ 2 / 24)) =O[𝓝[≠] 0]
      (fun dx ↦ dx ^ 4) := by
  have hpos : ∀ {c : ℝ}, 0 < c →
      (fun dx ↦ explicitAdjustedEig dx c - c * (1 + (c * dx) ^ 2 / 24)) =O[𝓝[>] 0]
        (fun dx ↦ dx ^ 4) := fun {c} hc ↦ by
    have hO := order_p_discreteWavenumber_asymptotic (m := 1) le_rfl hc
      (kTilde := fun dx ↦ explicitAdjustedEig dx c) (by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (div_pos two_pos hc)),
          self_mem_nhdsWithin] with dx hdx_lt hdx_pos
        have hdx_pos' : 0 < dx := hdx_pos
        have harg_le : c * dx / 2 ≤ 1 := by
          have h1 := mul_lt_mul_of_pos_left hdx_lt hc
          rw [mul_div_cancel₀ _ hc.ne'] at h1; linarith
        have hmul : explicitAdjustedEig dx c * dx = 2 * Real.arcsin (c * dx / 2) := by
          rw [explicitAdjustedEig_apply]; field_simp [hdx_pos'.ne']
        refine ⟨hmul ▸ ⟨mul_nonneg zero_le_two (Real.arcsin_nonneg.mpr (by positivity)),
          by linarith [Real.arcsin_le_pi_div_two (c * dx / 2)]⟩, ?_⟩
        rw [hmul, highOrderSecondDiffSymbol_apply, Finset.sum_range_one,
          secondDerivCoeff_values.1, one_mul, pow_one, mul_div_cancel_left₀ _ two_ne_zero,
          Real.sin_arcsin (by linarith [mul_pos hc hdx_pos'] : -1 ≤ c * dx / 2) harg_le]
        field_simp [hdx_pos'.ne']; ring)
    rw [show (fun dx ↦ explicitAdjustedEig dx c - c * (1 + (c * dx) ^ 2 / 24)) =
        fun dx ↦ explicitAdjustedEig dx c - c * (1 + (1 / 2) * secondDerivCoeff 1 * (c * dx) ^ 2)
      by ext dx; rw [secondDerivCoeff_values.2.1]; ring]
    exact hO.trans (Asymptotics.IsBigO.of_bound (c ^ 4) (Eventually.of_forall fun dx ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, abs_mul, abs_of_pos (pow_pos hc 4)]))
  have hsymm : ∀ {c : ℝ},
      ((fun dx ↦ explicitAdjustedEig dx c - c * (1 + (c * dx) ^ 2 / 24)) =O[𝓝[>] 0]
        (fun dx ↦ dx ^ 4)) →
      (fun dx ↦ explicitAdjustedEig dx c - c * (1 + (c * dx) ^ 2 / 24)) =O[𝓝[≠] 0]
        (fun dx ↦ dx ^ 4) := fun {c} hO ↦ by
    obtain ⟨C, hC⟩ := hO.bound
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hC)
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ),
      self_mem_nhdsWithin] with dx hball hne
    have hne' : dx ≠ 0 := hne
    have hspec :=
      hδ_prop (by simpa [Metric.mem_ball, Real.dist_eq] using hball) (abs_pos.mpr hne')
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · rwa [abs_of_neg hlt, show explicitAdjustedEig (-dx) c = explicitAdjustedEig dx c by
          simp only [explicitAdjustedEig_apply, mul_neg, neg_div, Real.arcsin_neg]; ring,
        show (c * -dx) ^ 2 = (c * dx) ^ 2 by ring, show (-dx) ^ 4 = dx ^ 4 by ring] at hspec
    · rwa [abs_of_pos hgt] at hspec
  rcases lt_trichotomy k 0 with hneg | rfl | hgt
  · refine (hsymm (hpos (neg_pos.mpr hneg))).neg_left.congr_left fun dx ↦ ?_
    simp only [explicitAdjustedEig_apply, neg_mul, neg_div, Real.arcsin_neg]; ring
  · exact Asymptotics.IsBigO.of_bound 0
      (Eventually.of_forall fun dx ↦ by simp [explicitAdjustedEig_apply])
  · exact hsymm (hpos hgt)

/-! ### Section 4: PPW Rule of Thumb, Large-$p$ Limit, and Numerical Bounds -/

/-- Exact equivalence between setting $\mathcal{E}_p = \varepsilon$ and choosing the grid
resolution $\mathrm{PPW} = 2\pi / (k \Delta x)$ via Recipe `recipe:PPW` (`eq:ppwPollution`). -/
theorem pollutionErrorApprox_eq_iff_ppwRule {p : ℕ} (hp : 1 ≤ p) {k L dx eps : ℝ}
    (hk : 0 < k) (hL : 0 < L) (hdx : 0 < dx) (heps : 0 < eps) :
    pollutionErrorApprox p k L dx = eps ↔
      2 * Real.pi / (k * dx) = ppwRule p (k * L / (2 * Real.pi)) eps := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hb_pos : 0 < secondDerivCoeff (p / 2) := secondDerivCoeff_pos (p / 2)
  set A : ℝ := (1 / 2) * secondDerivCoeff (p / 2) * (k * L) / eps
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  have hppw_eq : ppwRule p (k * L / (2 * Real.pi)) eps = 2 * Real.pi * A ^ ((1 : ℝ) / p) := by
    rw [ppwRule_apply, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
      show (Real.pi * secondDerivCoeff (p / 2)) * (k * L / (2 * Real.pi) / eps) = A by
        dsimp only [A]; field_simp [Real.pi_ne_zero, heps.ne']]
  rw [pollutionErrorApprox_apply, hppw_eq,
    show 2 * Real.pi / (k * dx) = 2 * Real.pi * (1 / (k * dx)) by ring,
    mul_right_inj' (by positivity : (2 * Real.pi : ℝ) ≠ 0),
    ← pow_left_inj₀ (by positivity : (0 : ℝ) ≤ 1 / (k * dx)) (by positivity) (by omega : p ≠ 0),
    show (A ^ ((1 : ℝ) / p)) ^ p = A by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA_nn, one_div_mul_cancel hp_pos.ne',
        Real.rpow_one], div_pow, one_pow]
  dsimp only [A]; rw [div_eq_div_iff (by positivity : (k * dx) ^ p ≠ 0) heps.ne', one_mul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma tendsto_const_rpow_one_div_two_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ ↦ c ^ ((1 : ℝ) / ((2 * m : ℕ) : ℝ))) atTop (𝓝 1) := by
  have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((2 * m : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (by simpa [Nat.cast_mul] using
      tendsto_natCast_atTop_atTop.const_mul_atTop (two_pos : (0 : ℝ) < 2))
  simpa [Function.comp_def] using
    (Real.continuousAt_const_rpow (a := c) (b := (0 : ℝ)) hc.ne').tendsto.comp hinv

/-- Large-order limit $(\pi b_m)^{1 / (2m)} \to 1 / 2$ as $m \to \infty$ (`pollution.tex:314`). -/
theorem tendsto_pi_mul_secondDerivCoeff_rpow :
    Tendsto (fun m : ℕ ↦ (Real.pi * secondDerivCoeff m) ^ ((1 : ℝ) / ((2 * m : ℕ) : ℝ)))
      atTop (𝓝 (1 / 2)) := by
  let e : ℕ → ℝ := fun m ↦ (1 : ℝ) / ((2 * m : ℕ) : ℝ)
  have hpow_root : ∀ m : ℕ, 1 ≤ m → ((1 / 4 : ℝ) ^ m) ^ e m = 1 / 2 := fun m hm ↦ by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (m : ℝ) * e m = 1 / 2 by dsimp only [e]; push_cast; field_simp [hm_ne],
      ← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hlow_lim : Tendsto
      (fun m : ℕ ↦ (Real.pi / 2) ^ e m * ((m + 1 : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) * (1 / 2))
      atTop (𝓝 (1 / 2)) := by
    have h2 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ) ^ (-(1 : ℝ) / (m : ℝ)))) atTop (𝓝 1) :=
      ((tendsto_rpow_div_mul_add (-1) 1 (-1) (by norm_num)).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
        fun m ↦ by dsimp only [Function.comp_def]; congr 1; ring
    simpa [e] using ((tendsto_const_rpow_one_div_two_mul (div_pos Real.pi_pos two_pos)).mul
      h2).mul_const (1 / 2 : ℝ)
  have hup_lim : Tendsto (fun m : ℕ ↦ (Real.pi ^ 2) ^ e m * (1 / 2)) atTop (𝓝 (1 / 2)) := by
    simpa [e] using
      (tendsto_const_rpow_one_div_two_mul (pow_pos Real.pi_pos 2)).mul_const (1 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hlow_in : (Real.pi / 2) * ((m + 1 : ℝ) ^ (-2 : ℝ)) * (1 / 4 : ℝ) ^ m ≤
        Real.pi * secondDerivCoeff m := by
      have hm1_pos : (0 : ℝ) < m + 1 := by positivity
      have hcb_pos : (0 : ℝ) < (m + 1).centralBinom := Nat.cast_pos.mpr (Nat.centralBinom_pos _)
      have hcb : ((m + 1).centralBinom : ℝ) ≤ 4 ^ (m + 1) := by
        exact_mod_cast Nat.centralBinom_le_four_pow (m + 1)
      rw [secondDerivCoeff_apply,
        show (Real.pi / 2) * ((m + 1 : ℝ) ^ (-2 : ℝ)) * (1 / 4 : ℝ) ^ m =
          (2 * Real.pi) / ((m + 1 : ℝ) ^ 2 * 4 ^ (m + 1)) by
        rw [Real.rpow_neg hm1_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          one_div_pow, pow_succ]; field_simp [hm1_pos.ne']; ring,
        show Real.pi * (2 / (((m + 1 : ℕ) : ℝ) ^ 2 * ((m + 1).centralBinom : ℝ))) =
          (2 * Real.pi) / ((m + 1 : ℝ) ^ 2 * ((m + 1).centralBinom : ℝ)) by push_cast; ring]
      gcongr
    have hmono := Real.rpow_le_rpow (z := e m) (by positivity) hlow_in
      (by dsimp only [e]; positivity)
    rwa [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), hpow_root m hm,
      ← Real.rpow_mul (by positivity), show (-2 : ℝ) * e m = -(1 : ℝ) / (m : ℝ) by
        dsimp only [e]; push_cast; field_simp [hm_pos.ne']] at hmono
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hcb_pos : (0 : ℝ) < (m + 1).centralBinom := Nat.cast_pos.mpr (Nat.centralBinom_pos _)
    have hsqrt_le : Real.sqrt (Real.pi * (((m + 1 : ℕ) : ℝ) + 1 / 2)) ≤ Real.pi * (m + 1) := by
      rw [Real.sqrt_le_left (by positivity)]; push_cast
      have : (m : ℝ) + 1 + 1 / 2 ≤ Real.pi * ((m : ℝ) + 1) ^ 2 := by
        nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) m]
      nlinarith [Real.pi_pos]
    have h4_le : (4 : ℝ) ^ (m + 1) ≤ ((m + 1).centralBinom : ℝ) * (Real.pi * (m + 1)) :=
      ((div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp
        (Nat.four_pow_div_sqrt_pi_mul_lt_centralBinom (m + 1))).le.trans
        (mul_le_mul_of_nonneg_left hsqrt_le hcb_pos.le)
    have hup_in : Real.pi * secondDerivCoeff m ≤ Real.pi ^ 2 * (1 / 4 : ℝ) ^ m := by
      rw [secondDerivCoeff_apply,
        show Real.pi ^ 2 * (1 / 4 : ℝ) ^ m = 4 * Real.pi ^ 2 / (4 : ℝ) ^ (m + 1) by
          rw [one_div_pow, pow_succ]; field_simp; ring,
        show Real.pi * (2 / (((m + 1 : ℕ) : ℝ) ^ 2 * ((m + 1).centralBinom : ℝ))) =
          2 * Real.pi / ((m + 1 : ℝ) ^ 2 * ((m + 1).centralBinom : ℝ)) by push_cast; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hm1 : (1 : ℝ) ≤ m + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith [mul_le_mul_of_nonneg_left h4_le (by positivity : 0 ≤ 2 * Real.pi),
        mul_le_mul_of_nonneg_right (by nlinarith : (m + 1 : ℝ) ≤ 2 * (m + 1 : ℝ) ^ 2) hcb_pos.le,
        sq_nonneg Real.pi]
    have hmono := Real.rpow_le_rpow (z := e m)
      (mul_nonneg Real.pi_pos.le (secondDerivCoeff_pos m).le) hup_in
      (by dsimp only [e]; positivity)
    conv_rhs at hmono => rw [Real.mul_rpow (by positivity) (by positivity), hpow_root m hm]
    exact hmono

/-- Large-order limit $\lim_{m \to \infty} \mathrm{PPW}_{2m}(N_\Lambda, \varepsilon) = \pi$
(`pollution.tex:314`). -/
theorem tendsto_ppwRule_atTop {NLam eps : ℝ} (hN : 0 < NLam) (heps : 0 < eps) :
    Tendsto (fun m : ℕ ↦ ppwRule (2 * m) NLam eps) atTop (𝓝 Real.pi) := by
  have hlim := (tendsto_pi_mul_secondDerivCoeff_rpow.const_mul (2 * Real.pi)).mul
    (tendsto_const_rpow_one_div_two_mul (div_pos hN heps))
  rw [show 2 * Real.pi * (1 / 2) * 1 = Real.pi by ring] at hlim
  exact hlim.congr fun m ↦ by simp [ppwRule_apply]

/-- Rigorous numerical bounds for `ppwRule` at $N_\Lambda = 100$, $\varepsilon = 10^{-2}$
matching `pollution.tex:329` ($\mathrm{PPW}_2 \approx 321$, $\mathrm{PPW}_4 \approx 27$). -/
theorem ppwRule_numerical_bounds :
    (321 < ppwRule 2 100 (1 / 100) ∧ ppwRule 2 100 (1 / 100) < 322) ∧
      (27 < ppwRule 4 100 (1 / 100) ∧ ppwRule 4 100 (1 / 100) < 28) := by
  have hpow : ∀ {a : ℝ} {n : ℕ}, 0 ≤ a → n ≠ 0 → (a ^ ((1 : ℝ) / (n : ℝ))) ^ n = a :=
    fun ha hn ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hn), Real.rpow_one]
  have h2_sq : ppwRule 2 100 (1 / 100) ^ 2 = (10000 / 3 : ℝ) * Real.pi ^ 3 := by
    rw [ppwRule_apply, show 2 / 2 = 1 by norm_num, secondDerivCoeff_values.2.1, mul_pow, mul_pow,
      hpow (by positivity) (by norm_num), hpow (by positivity) (by norm_num)]; ring
  have h4_pow : ppwRule 4 100 (1 / 100) ^ 4 = (16000 / 9 : ℝ) * Real.pi ^ 5 := by
    rw [ppwRule_apply, show 4 / 2 = 2 by norm_num, secondDerivCoeff_values.2.2.1, mul_pow,
      mul_pow, hpow (by positivity) (by norm_num), hpow (by positivity) (by norm_num)]; ring
  have hpi : ∀ n ≠ 0, (3.1415 : ℝ) ^ n < Real.pi ^ n ∧ Real.pi ^ n < (3.1416 : ℝ) ^ n :=
    fun n hn ↦ ⟨pow_lt_pow_left₀ Real.pi_gt_d4 (by norm_num) hn,
      pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le hn⟩
  have ⟨h3l, h3h⟩ := hpi 3 (by norm_num); have ⟨h5l, h5h⟩ := hpi 5 (by norm_num)
  have hnn : ∀ p, 0 ≤ ppwRule p 100 (1 / 100) := fun p ↦ by
    rw [ppwRule_apply]; have := secondDerivCoeff_pos (p / 2); positivity
  exact ⟨⟨lt_of_pow_lt_pow_left₀ 2 (hnn 2) (by rw [h2_sq]; norm_num at h3l; linarith),
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [h2_sq]; norm_num at h3h; linarith)⟩,
    ⟨lt_of_pow_lt_pow_left₀ 4 (hnn 4) (by rw [h4_pow]; norm_num at h5l; linarith),
      lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [h4_pow]; norm_num at h5h; linarith)⟩⟩

end Papers.arxiv_2504_03074
