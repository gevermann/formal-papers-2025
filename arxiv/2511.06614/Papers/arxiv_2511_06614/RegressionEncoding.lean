module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruyin Wan, George Em Karniadakis, Panos
   Stinis, "From LIF to QIF: Toward Differentiable Spiking Neurons for Scientific Machine
   Learning", arXiv:2511.06614 (v1), https://arxiv.org/abs/2511.06614. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06614.Pseudospike
public import Papers.arxiv_2511_06614.SpikeTiming
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Spiking Regression Encodings, Temporal-Difference Readout, and SciML PDE Identities

Formalizes Section 2.2 (DeepONet inner-product operator pairing), Section 3.4 (Gaussian receptive
field and direct affine input-spike encodings plus temporal-difference two-neuron output readout),
and the analytical PDE benchmark identities of Section 4 (1D Poisson hard-constrained PINN trial
ansatz and exact solution, and exact (2+1)D Beltrami flow solving the incompressible
Navier--Stokes equations with initial and boundary conditions).

## Main declarations

- `deepONetEval`: branch-trunk operator evaluation $\sum_{i=1}^p B_i(f)\,T_i(y)$.
- `grfCenter`, `grfSigma`, `grfResponse`, `grfSpikeTime`: Gaussian receptive field (GRF) centers,
  overlap width, unnormalized Gaussian activation, and normalized spike-time encoding.
- `hasDerivAt_comp_spikeEncoding`: multivariate chain rule
  $d(u \circ \mathbf{t})/dX = \sum_{i=0}^{m-1} (\partial u / \partial t_i)\,(dt_i / dX)$.
- `directSpikeEncode`: affine input-to-spike-time encoding
  $X^{(t)} = (1 - (X - X_{\min})/(X_{\max} - X_{\min}))\,t_{\mathrm{trans}}$, together with its
  endpoint mapping, smoothness, and constant slope.
- `spikeDiffReadout`: two-neuron temporal-difference readout $t_{2,\mathrm{out}} -
  t_{1,\mathrm{out}}$, its smoothness, exact derivative, and surjectivity onto all real (positive,
  zero, and negative) regression targets.
- `poissonHardConstraint`, `poisson1DExactSol`, `poisson1DExactSol_neg_second_deriv`: hard
  Dirichlet boundary multiplier $x(1 - x) N(x)$ and exact solution $u(x) = 2\sin(\pi x)$ of
  $-u_{xx} = 2\pi^2 \sin(\pi x)$ with $u(0) = u(1) = 0$.
- `beltramiU`, `beltramiV`, `beltramiP`: exact (2+1)D Beltrami velocity-pressure field satisfying
  incompressibility $u_x + v_y = 0$, the $x$- and $y$-momentum Navier--Stokes equations, and the
  prescribed initial and boundary data on $[-1, 1]^2 \times [0, 1]$.

## Source correspondence

- `manuscript.tex` (`arXiv:2511.06614v1`), Section 2.2 (line 150),
  Section 3.4.1 (Eqs. 39--44), Section 3.4.2 (Eq. 45), Section 4.3.1 (lines 831--835), and
  Section 4.3.3 (lines 883--891).
-/

public section

namespace Papers.arxiv_2511_06614

open Finset

/-! ### DeepONet Operator Pairing (Section 2.2) -/

/-- DeepONet branch-trunk inner-product operator approximation
`∑ i : Fin p, B i f * T i y` mapping an input function `f : F` and evaluation coordinate `y : Y`
to a real output value. -/
noncomputable def deepONetEval {F Y : Type*} {p : ℕ}
    (B : Fin p → F → ℝ) (T : Fin p → Y → ℝ) (f : F) (y : Y) : ℝ :=
  ∑ i : Fin p, B i f * T i y

theorem deepONetEval_def {F Y : Type*} {p : ℕ}
    (B : Fin p → F → ℝ) (T : Fin p → Y → ℝ) (f : F) (y : Y) :
    deepONetEval B T f y = ∑ i : Fin p, B i f * T i y := by
  unfold deepONetEval; rfl

/-- Smoothness of `y ↦ deepONetEval B T f y` whenever every trunk basis function `T i` is `C^n`
smooth (e.g., produced by a smooth QIF spiking trunk network). -/
theorem contDiff_deepONetEval {n : ℕ∞} {F : Type*} {p : ℕ}
    (B : Fin p → F → ℝ) (T : Fin p → ℝ → ℝ)
    (hT : ∀ i : Fin p, ContDiff ℝ n (T i)) (f : F) :
    ContDiff ℝ n (fun y ↦ deepONetEval B T f y) := by
  unfold deepONetEval
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (hT i)

/-! ### Gaussian Receptive Field (GRF) and Direct Affine Input Encodings (Section 3.4.1) -/

/-- Receptive center `c_i = X_min + i * (X_max - X_min) / m` of the `i`-th GRF encoding neuron. -/
noncomputable def grfCenter (Xmin Xmax : ℝ) (m i : ℕ) : ℝ :=
  Xmin + (i : ℝ) * ((Xmax - Xmin) / (m : ℝ))

theorem grfCenter_def (Xmin Xmax : ℝ) (m i : ℕ) :
    grfCenter Xmin Xmax m i = Xmin + (i : ℝ) * ((Xmax - Xmin) / (m : ℝ)) := by
  unfold grfCenter; rfl

/-- GRF width parameter `σ = (X_max - X_min) / (β * (m - 2))` for `m > 2` and overlap factor
`β > 0` (using real subtraction `(m : ℝ) - 2` to avoid `ℕ` truncation). -/
noncomputable def grfSigma (Xmin Xmax β : ℝ) (m : ℕ) : ℝ :=
  (Xmax - Xmin) / (β * ((m : ℝ) - 2))

theorem grfSigma_def (Xmin Xmax β : ℝ) (m : ℕ) :
    grfSigma Xmin Xmax β m = (Xmax - Xmin) / (β * ((m - 2 : ℝ))) := by
  unfold grfSigma; rfl

/-- Strict positivity of `grfSigma Xmin Xmax β m` when `Xmin < Xmax`, `0 < β`, and `2 < m`. -/
theorem grfSigma_pos {Xmin Xmax β : ℝ} {m : ℕ}
    (hX : Xmin < Xmax) (hβ : 0 < β) (hm : 2 < m) :
    0 < grfSigma Xmin Xmax β m := by
  rw [grfSigma_def]
  have hm' : (2 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  exact div_pos (sub_pos.2 hX) (mul_pos hβ (sub_pos.2 hm'))

/-- Gaussian receptive field activation `r_i(X) = exp(-(X - c)² / (2 σ²))`. -/
noncomputable def grfResponse (c σ X : ℝ) : ℝ :=
  Real.exp (-(X - c) ^ 2 / (2 * σ ^ 2))

theorem grfResponse_def (c σ X : ℝ) :
    grfResponse c σ X = Real.exp (-(X - c) ^ 2 / (2 * σ ^ 2)) := by
  unfold grfResponse; rfl

/-- `grfResponse c σ` attains its global maximum `1` at `X = c` and satisfies
`0 < grfResponse c σ X ≤ 1` for `σ ≠ 0`. -/
theorem grfResponse_mem_Ioc {c σ : ℝ} (hσ : σ ≠ 0) (X : ℝ) :
    grfResponse c σ X ∈ Set.Ioc 0 1 ∧ grfResponse c σ c = 1 := by
  rw [grfResponse_def, grfResponse_def]
  have hpos : 0 < 2 * σ ^ 2 := by positivity
  have hle : -(X - c) ^ 2 / (2 * σ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) hpos.le
  refine ⟨⟨Real.exp_pos _, Real.exp_le_one_iff.2 hle⟩, ?_⟩
  simp

/-- Normalized GRF spike time `t_i(X) = (1 - grfResponse c σ X / rMax) * T`. -/
noncomputable def grfSpikeTime (T rMax c σ X : ℝ) : ℝ :=
  (1 - grfResponse c σ X / rMax) * T

theorem grfSpikeTime_def (T rMax c σ X : ℝ) :
    grfSpikeTime T rMax c σ X = (1 - grfResponse c σ X / rMax) * T := by
  unfold grfSpikeTime; rfl

/-- Exact derivative of `X ↦ grfSpikeTime T rMax c σ X` for `σ ≠ 0` and `rMax ≠ 0`. -/
theorem hasDerivAt_grfSpikeTime {T rMax c σ : ℝ} (hσ : σ ≠ 0) (hr : rMax ≠ 0) (X : ℝ) :
    HasDerivAt (grfSpikeTime T rMax c σ)
      (((X - c) / (σ ^ 2 * rMax)) * grfResponse c σ X * T) X := by
  have hquad : HasDerivAt (fun x : ℝ ↦ -(x - c) ^ 2 / (2 * σ ^ 2))
      (-(1 * (X - c) + (X - c) * 1) / (2 * σ ^ 2)) X := by
    have hsub : HasDerivAt (fun x : ℝ ↦ x - c) 1 X := (hasDerivAt_id X).sub_const c
    have hsq0 : HasDerivAt ((fun x : ℝ ↦ x - c) * (fun x : ℝ ↦ x - c))
        (1 * (X - c) + (X - c) * 1) X := hsub.mul hsub
    have hsq : HasDerivAt (fun x : ℝ ↦ (x - c) ^ 2) (1 * (X - c) + (X - c) * 1) X := by
      convert hsq0 using 1
      ext x
      simp [sq]
    exact hsq.neg.div_const (2 * σ ^ 2)
  have hexp : HasDerivAt (grfResponse c σ)
      (Real.exp (-(X - c) ^ 2 / (2 * σ ^ 2)) *
        (-(1 * (X - c) + (X - c) * 1) / (2 * σ ^ 2))) X := by
    unfold grfResponse
    exact (Real.hasDerivAt_exp _).comp X hquad
  have h1 := ((hasDerivAt_const X (1 : ℝ)).sub (hexp.div_const rMax)).mul_const T
  have hval :
      (0 - Real.exp (-(X - c) ^ 2 / (2 * σ ^ 2)) *
        (-(1 * (X - c) + (X - c) * 1) / (2 * σ ^ 2)) / rMax) * T =
      ((X - c) / (σ ^ 2 * rMax)) * grfResponse c σ X * T := by
    rw [grfResponse_def]
    field_simp [hσ, hr]
    ring
  unfold grfSpikeTime
  rwa [hval] at h1

/-- `grfSpikeTime T rMax c σ` is `C^n` smooth on `ℝ` for every `n : ℕ∞`. -/
theorem contDiff_grfSpikeTime {n : ℕ∞} (T rMax c σ : ℝ) :
    ContDiff ℝ n (grfSpikeTime T rMax c σ) := by
  unfold grfSpikeTime grfResponse
  have harg : ContDiff ℝ n (fun x : ℝ ↦ -(x - c) ^ 2 / (2 * σ ^ 2)) :=
    (((contDiff_id.sub contDiff_const).pow 2).neg).div_const _
  exact (contDiff_const.sub (harg.exp.div_const rMax)).mul contDiff_const

/-- Multi-channel spike-encoding chain rule (`du / dX = ∑_{i=0}^{m-1} (∂u / ∂t_i) * (dt_i / dX)`):
if the network output `u : (Fin m → ℝ) → ℝ` has Fréchet derivative `du` at the encoded
spike-time vector `t(X)` and each channel `t i` has derivative `dt i` at `X`, then `u ∘ t` is
differentiable at `X` with derivative `∑ i : Fin m, du (fun j ↦ if i = j then 1 else 0) * dt i`. -/
theorem hasDerivAt_comp_spikeEncoding {m : ℕ}
    {u : (Fin m → ℝ) → ℝ} {du : (Fin m → ℝ) →L[ℝ] ℝ}
    {t : Fin m → ℝ → ℝ} {dt : Fin m → ℝ} {X : ℝ}
    (hu : HasFDerivAt u du (fun i ↦ t i X))
    (ht : ∀ i : Fin m, HasDerivAt (t i) (dt i) X) :
    HasDerivAt (fun x ↦ u (fun i ↦ t i x))
      (∑ i : Fin m, du (fun j ↦ if i = j then 1 else 0) * dt i) X := by
  have ht_f : HasFDerivAt (fun x i ↦ t i x)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (dt i)) X :=
    hasFDerivAt_pi.2 fun i ↦ (ht i).hasFDerivAt
  have hcomp_f : HasFDerivAt (u ∘ fun x i ↦ t i x)
      (du.comp (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.toSpanSingleton ℝ (dt i))) X :=
    hu.comp X ht_f
  have hd := hcomp_f.hasDerivAt
  have heval :
      (du.comp (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.toSpanSingleton ℝ (dt i))) 1 =
      ∑ i : Fin m, du (fun j ↦ if i = j then 1 else 0) * dt i := by
    let v : Fin m → ℝ := fun i ↦ dt i
    have hv : (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.toSpanSingleton ℝ (dt i)) 1 = v := by
      ext i
      simp [v]
    change du ((ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.toSpanSingleton ℝ (dt i)) 1) = _
    rw [hv]
    have hlin := du.toLinearMap.pi_apply_eq_sum_univ v
    change du.toLinearMap v = _
    rw [hlin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [v, mul_comm]
  rwa [heval] at hd

/-- Direct affine input-to-spike-time encoding
`X^(t) = (1 - (X - X_min) / (X_max - X_min)) * t_trans` mapping `[X_min, X_max]` onto
`[0, t_trans]` with larger inputs spiking earlier. -/
noncomputable def directSpikeEncode (Xmin Xmax tTrans X : ℝ) : ℝ :=
  (1 - (X - Xmin) / (Xmax - Xmin)) * tTrans

theorem directSpikeEncode_def (Xmin Xmax tTrans X : ℝ) :
    directSpikeEncode Xmin Xmax tTrans X =
      (1 - (X - Xmin) / (Xmax - Xmin)) * tTrans := by
  unfold directSpikeEncode; rfl

/-- Endpoint and range properties of `directSpikeEncode`: `X_max` spikes at `0`, `X_min` spikes at
`t_trans`, and `[X_min, X_max]` maps into `[0, t_trans]` for `X_min < X_max` and `0 ≤ t_trans`. -/
theorem directSpikeEncode_endpoints_and_mem_Icc {Xmin Xmax tTrans X : ℝ}
    (hX : Xmin < Xmax) (ht : 0 ≤ tTrans) (hmem : X ∈ Set.Icc Xmin Xmax) :
    directSpikeEncode Xmin Xmax tTrans Xmin = tTrans ∧
    directSpikeEncode Xmin Xmax tTrans Xmax = 0 ∧
    directSpikeEncode Xmin Xmax tTrans X ∈ Set.Icc 0 tTrans := by
  have hne : Xmax - Xmin ≠ 0 := (sub_pos.2 hX).ne'
  have hpos : 0 < Xmax - Xmin := sub_pos.2 hX
  rw [directSpikeEncode_def, directSpikeEncode_def, directSpikeEncode_def]
  refine ⟨by simp, by rw [div_self hne, sub_self, zero_mul], ⟨?_, ?_⟩⟩
  · have hq : (X - Xmin) / (Xmax - Xmin) ≤ 1 :=
      (div_le_one hpos).2 (sub_le_sub_right hmem.2 Xmin)
    exact mul_nonneg (sub_nonneg.2 hq) ht
  · have hq : 0 ≤ (X - Xmin) / (Xmax - Xmin) :=
      div_nonneg (sub_nonneg.2 hmem.1) hpos.le
    exact mul_le_of_le_one_left ht (by linarith)

/-- Exact constant derivative `-t_trans / (X_max - X_min)` of `directSpikeEncode`. -/
theorem hasDerivAt_directSpikeEncode {Xmin Xmax : ℝ} (hX : Xmin < Xmax) (tTrans X : ℝ) :
    HasDerivAt (directSpikeEncode Xmin Xmax tTrans) (-tTrans / (Xmax - Xmin)) X := by
  have hne : Xmax - Xmin ≠ 0 := (sub_pos.2 hX).ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ (x - Xmin) / (Xmax - Xmin)) (1 / (Xmax - Xmin)) X :=
    ((hasDerivAt_id X).sub_const Xmin).div_const (Xmax - Xmin)
  have h2 := ((hasDerivAt_const X (1 : ℝ)).sub h1).mul_const tTrans
  have hval : (0 - 1 / (Xmax - Xmin)) * tTrans = -tTrans / (Xmax - Xmin) := by
    field_simp [hne]
    ring
  unfold directSpikeEncode
  rwa [hval] at h2

/-- `directSpikeEncode Xmin Xmax tTrans` is `C^n` smooth on `ℝ` for every `n : ℕ∞`. -/
theorem contDiff_directSpikeEncode {n : ℕ∞} (Xmin Xmax tTrans : ℝ) :
    ContDiff ℝ n (directSpikeEncode Xmin Xmax tTrans) := by
  unfold directSpikeEncode
  exact (contDiff_const.sub ((contDiff_id.sub contDiff_const).div_const _)).mul contDiff_const

/-! ### Two-Neuron Temporal-Difference Readout (Section 3.4.2) -/

/-- Temporal-difference readout `f(x) = t_{2,out}(x) - t_{1,out}(x)` between the first output spike
times of two QIF output neurons. -/
noncomputable def spikeDiffReadout {α : Type*} (tOut1 tOut2 : α → ℝ) (x : α) : ℝ :=
  tOut2 x - tOut1 x

theorem spikeDiffReadout_def {α : Type*} (tOut1 tOut2 : α → ℝ) (x : α) :
    spikeDiffReadout tOut1 tOut2 x = tOut2 x - tOut1 x := by
  unfold spikeDiffReadout; rfl

/-- Unlike a single positive spike time, the temporal-difference readout of two positive spike
times `(t₁, t₂) ∈ (t₀, +∞)²` surjects onto all of `ℝ` (representing positive, zero, and negative
regression targets). -/
theorem spikeDiffReadout_surjective_of_gt (t₀ y : ℝ) :
    ∃ t₁ > t₀, ∃ t₂ > t₀, t₂ - t₁ = y := by
  refine ⟨t₀ + 1 + max (-y) 0, ?_, t₀ + 1 + max (-y) 0 + y, ?_, by ring⟩
  · have h0 : 0 ≤ max (-y) 0 := le_max_right _ _
    linarith
  · have hy : -y ≤ max (-y) 0 := le_max_left _ _
    linarith

/-- Smoothness and exact derivative of `spikeDiffReadout` when composed with differentiable QIF
output spike-time maps. -/
theorem hasDerivAt_spikeDiffReadout {tOut1 tOut2 : ℝ → ℝ} {x dt1 dt2 : ℝ}
    (h1 : HasDerivAt tOut1 dt1 x) (h2 : HasDerivAt tOut2 dt2 x) :
    HasDerivAt (spikeDiffReadout tOut1 tOut2) (dt2 - dt1) x := by
  unfold spikeDiffReadout
  exact h2.sub h1

theorem contDiff_spikeDiffReadout {n : ℕ∞} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tOut1 tOut2 : E → ℝ}
    (h1 : ContDiff ℝ n tOut1) (h2 : ContDiff ℝ n tOut2) :
    ContDiff ℝ n (spikeDiffReadout tOut1 tOut2) := by
  unfold spikeDiffReadout
  exact h2.sub h1

/-! ### End-to-End Differentiability of Single-Neuron QIF Regression Readout -/

/-- End-to-end differentiability of a QIF regression block combining `directSpikeEncode`, two
single-input QIF output neurons with weights `w₁, w₂` and initial phases `φ₀₁, φ₀₂`, and
`spikeDiffReadout`. -/
theorem contDiffOn_qifRegressionBlock {n : ℕ∞} {τₘ I₀ Xmin Xmax tTrans : ℝ}
    (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (φ₀₁ φ₀₂ w₁ w₂ : ℝ) :
    ContDiffOn ℝ n
      (spikeDiffReadout
        (fun x ↦ singleInputSpikeTime τₘ I₀ φ₀₁ w₁ (directSpikeEncode Xmin Xmax tTrans x))
        (fun x ↦ singleInputSpikeTime τₘ I₀ φ₀₂ w₂ (directSpikeEncode Xmin Xmax tTrans x)))
      {x : ℝ | φ₀₁ + directSpikeEncode Xmin Xmax tTrans x ∈ Set.Ioo 0 (phiTheta τₘ I₀) ∧
               φ₀₂ + directSpikeEncode Xmin Xmax tTrans x ∈ Set.Ioo 0 (phiTheta τₘ I₀)} := by
  let S : Set ℝ :=
    {x : ℝ | φ₀₁ + directSpikeEncode Xmin Xmax tTrans x ∈ Set.Ioo 0 (phiTheta τₘ I₀) ∧
             φ₀₂ + directSpikeEncode Xmin Xmax tTrans x ∈ Set.Ioo 0 (phiTheta τₘ I₀)}
  have henc : ContDiff ℝ n (directSpikeEncode Xmin Xmax tTrans) :=
    contDiff_directSpikeEncode Xmin Xmax tTrans
  have h1 : ContDiffOn ℝ n
      (fun x ↦ singleInputSpikeTime τₘ I₀ φ₀₁ w₁ (directSpikeEncode Xmin Xmax tTrans x)) S :=
    (contDiffOn_singleInputSpikeTime hτ hI φ₀₁).comp
      (contDiff_const.prodMk henc).contDiffOn (fun _ hx ↦ hx.1)
  have h2 : ContDiffOn ℝ n
      (fun x ↦ singleInputSpikeTime τₘ I₀ φ₀₂ w₂ (directSpikeEncode Xmin Xmax tTrans x)) S :=
    (contDiffOn_singleInputSpikeTime hτ hI φ₀₂).comp
      (contDiff_const.prodMk henc).contDiffOn (fun _ hx ↦ hx.2)
  unfold spikeDiffReadout
  exact h2.sub h1

/-! ### PINN PDE Benchmark Identities (Section 4.3.1 and Section 4.3.3) -/

/-- Hard-constrained 1D Dirichlet trial function `x * (1 - x) * N(x)` vanishing identically at
`x = 0` and `x = 1` for every network output `N : ℝ → ℝ` (Section 4.3.1). -/
noncomputable def poissonHardConstraint (N : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * (1 - x) * N x

theorem poissonHardConstraint_boundary (N : ℝ → ℝ) :
    poissonHardConstraint N 0 = 0 ∧ poissonHardConstraint N 1 = 0 := by
  simp [poissonHardConstraint]

/-- Analytical solution `u(x) = 2 * sin(π * x)` of the 1D Poisson PINN benchmark
`-u''(x) = 2 * π^2 * sin(π * x)` on `[0, 1]` with `u(0) = u(1) = 0` (Section 4.3.1). -/
noncomputable def poisson1DExactSol (x : ℝ) : ℝ :=
  2 * Real.sin (Real.pi * x)

theorem poisson1DExactSol_boundary :
    poisson1DExactSol 0 = 0 ∧ poisson1DExactSol 1 = 0 := by
  simp [poisson1DExactSol]

/-- First and second derivatives of `poisson1DExactSol`, confirming `-u_{xx} = 2 π² sin(π x)`. -/
theorem poisson1DExactSol_neg_second_deriv (x : ℝ) :
    HasDerivAt poisson1DExactSol (2 * Real.pi * Real.cos (Real.pi * x)) x ∧
    HasDerivAt (fun y ↦ 2 * Real.pi * Real.cos (Real.pi * y))
      (-(2 * Real.pi ^ 2 * Real.sin (Real.pi * x))) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  constructor
  · have hsin : HasDerivAt (Real.sin ∘ fun y : ℝ ↦ Real.pi * y)
        (Real.cos (Real.pi * x) * Real.pi) x :=
      (Real.hasDerivAt_sin (Real.pi * x)).comp x hlin
    have hmul := hsin.const_mul 2
    have hval : 2 * (Real.cos (Real.pi * x) * Real.pi) =
        2 * Real.pi * Real.cos (Real.pi * x) := by ring
    unfold poisson1DExactSol
    rwa [hval] at hmul
  · have hcos : HasDerivAt (Real.cos ∘ fun y : ℝ ↦ Real.pi * y)
        (-Real.sin (Real.pi * x) * Real.pi) x :=
      (Real.hasDerivAt_cos (Real.pi * x)).comp x hlin
    have hmul := hcos.const_mul (2 * Real.pi)
    have hval : 2 * Real.pi * (-Real.sin (Real.pi * x) * Real.pi) =
        -(2 * Real.pi ^ 2 * Real.sin (Real.pi * x)) := by ring
    rwa [hval] at hmul

/-- Horizontal velocity `u(x, y, t) = -cos(x) sin(y) e^{-2t}` of the (2+1)D Beltrami flow
(Section 4.3.3). -/
noncomputable def beltramiU (x y t : ℝ) : ℝ :=
  -Real.cos x * Real.sin y * Real.exp (-2 * t)

/-- Vertical velocity `v(x, y, t) = sin(x) cos(y) e^{-2t}` of the (2+1)D Beltrami flow
(Section 4.3.3). -/
noncomputable def beltramiV (x y t : ℝ) : ℝ :=
  Real.sin x * Real.cos y * Real.exp (-2 * t)

/-- Associated pressure field `p(x, y, t) = -(1 / 4) (cos(2x) + cos(2y)) e^{-4t}` balancing the
convective acceleration of the (2+1)D Beltrami flow. -/
noncomputable def beltramiP (x y t : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * (Real.cos (2 * x) + Real.cos (2 * y)) * Real.exp (-4 * t)

/-- Verification of the initial and boundary conditions of `beltramiU` and `beltramiV` on
`[-1, 1]² × [0, 1]` (lines 888--890 of `manuscript.tex`). -/
theorem beltrami_initial_and_boundary (x y t : ℝ) :
    beltramiU x y 0 = -Real.cos x * Real.sin y ∧
    beltramiV x y 0 = Real.sin x * Real.cos y ∧
    beltramiU 1 y t = -Real.cos 1 * Real.sin y * Real.exp (-2 * t) ∧
    beltramiU (-1) y t = -Real.cos 1 * Real.sin y * Real.exp (-2 * t) ∧
    beltramiU x 1 t = -Real.cos x * Real.sin 1 * Real.exp (-2 * t) ∧
    beltramiU x (-1) t = Real.cos x * Real.sin 1 * Real.exp (-2 * t) ∧
    beltramiV 1 y t = Real.sin 1 * Real.cos y * Real.exp (-2 * t) ∧
    beltramiV (-1) y t = -Real.sin 1 * Real.cos y * Real.exp (-2 * t) ∧
    beltramiV x 1 t = Real.sin x * Real.cos 1 * Real.exp (-2 * t) ∧
    beltramiV x (-1) t = Real.sin x * Real.cos 1 * Real.exp (-2 * t) := by
  simp [beltramiU, beltramiV]

/-- Exact verification that `(beltramiU, beltramiV, beltramiP)` satisfies the divergence-free
incompressibility law `u_x + v_y = 0` and both 2D incompressible Navier--Stokes momentum equations
`u_t + u u_x + v u_y = -p_x + (u_{xx} + u_{yy})` and
`v_t + u v_x + v v_y = -p_y + (v_{xx} + v_{yy})` at every `(x, y, t) ∈ ℝ³` (Note: line 890 of
`manuscript.tex` contains a typographical `cos(1)` instead of `sin(1)` in `v(±1, y, t)`, recorded
in `README.md#formalization-notes` via `beltrami_boundary_typo_counterexample`). -/
theorem beltrami_navier_stokes_equations (x y t : ℝ) :
    let ux := Real.sin x * Real.sin y * Real.exp (-2 * t)
    let uy := -Real.cos x * Real.cos y * Real.exp (-2 * t)
    let ut := 2 * Real.cos x * Real.sin y * Real.exp (-2 * t)
    let uxx := Real.cos x * Real.sin y * Real.exp (-2 * t)
    let uyy := Real.cos x * Real.sin y * Real.exp (-2 * t)
    let vx := Real.cos x * Real.cos y * Real.exp (-2 * t)
    let vy := -Real.sin x * Real.sin y * Real.exp (-2 * t)
    let vt := -2 * Real.sin x * Real.cos y * Real.exp (-2 * t)
    let vxx := -Real.sin x * Real.cos y * Real.exp (-2 * t)
    let vyy := -Real.sin x * Real.cos y * Real.exp (-2 * t)
    let px := (1 / 2 : ℝ) * Real.sin (2 * x) * Real.exp (-4 * t)
    let py := (1 / 2 : ℝ) * Real.sin (2 * y) * Real.exp (-4 * t)
    HasDerivAt (fun x' ↦ beltramiU x' y t) ux x ∧
    HasDerivAt (fun y' ↦ beltramiU x y' t) uy y ∧
    HasDerivAt (fun t' ↦ beltramiU x y t') ut t ∧
    HasDerivAt (fun x' ↦ Real.sin x' * Real.sin y * Real.exp (-2 * t)) uxx x ∧
    HasDerivAt (fun y' ↦ -Real.cos x * Real.cos y' * Real.exp (-2 * t)) uyy y ∧
    HasDerivAt (fun x' ↦ beltramiV x' y t) vx x ∧
    HasDerivAt (fun y' ↦ beltramiV x y' t) vy y ∧
    HasDerivAt (fun t' ↦ beltramiV x y t') vt t ∧
    HasDerivAt (fun x' ↦ Real.cos x' * Real.cos y * Real.exp (-2 * t)) vxx x ∧
    HasDerivAt (fun y' ↦ -Real.sin x * Real.sin y' * Real.exp (-2 * t)) vyy y ∧
    HasDerivAt (fun x' ↦ beltramiP x' y t) px x ∧
    HasDerivAt (fun y' ↦ beltramiP x y' t) py y ∧
    ux + vy = 0 ∧
    ut + (beltramiU x y t * ux + beltramiV x y t * uy) = -px + (uxx + uyy) ∧
    vt + (beltramiU x y t * vx + beltramiV x y t * vy) = -py + (vxx + vyy) := by
  dsimp only
  have hexp2 : HasDerivAt (fun t' : ℝ ↦ Real.exp (-2 * t')) (Real.exp (-2 * t) * (-2)) t := by
    have hl : HasDerivAt (fun t' : ℝ ↦ -2 * t') (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    exact (Real.hasDerivAt_exp (-2 * t)).comp t hl
  have hexp_eq : Real.exp (-2 * t) * Real.exp (-2 * t) = Real.exp (-4 * t) := by
    rw [← Real.exp_add]
    ring_nf
  have hsin2x : Real.sin (2 * x) = 2 * Real.sin x * Real.cos x := Real.sin_two_mul x
  have hsin2y : Real.sin (2 * y) = 2 * Real.sin y * Real.cos y := Real.sin_two_mul y
  have hsc_x : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  have hsc_y : Real.sin y ^ 2 + Real.cos y ^ 2 = 1 := Real.sin_sq_add_cos_sq y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold beltramiU
    simpa [mul_assoc] using
      (((Real.hasDerivAt_cos x).neg.mul_const (Real.sin y)).mul_const (Real.exp (-2 * t)))
  · unfold beltramiU
    have h := ((Real.hasDerivAt_sin y).const_mul (-Real.cos x)).mul_const (Real.exp (-2 * t))
    simpa [mul_assoc] using h
  · unfold beltramiU
    have h := hexp2.const_mul (-Real.cos x * Real.sin y)
    convert h using 1
    ring
  · simpa [mul_assoc] using
      (((Real.hasDerivAt_sin x).mul_const (Real.sin y)).mul_const (Real.exp (-2 * t)))
  · have h := ((Real.hasDerivAt_cos y).const_mul (-Real.cos x)).mul_const (Real.exp (-2 * t))
    convert h using 1
    ring
  · unfold beltramiV
    simpa [mul_assoc] using
      (((Real.hasDerivAt_sin x).mul_const (Real.cos y)).mul_const (Real.exp (-2 * t)))
  · unfold beltramiV
    have h := ((Real.hasDerivAt_cos y).const_mul (Real.sin x)).mul_const (Real.exp (-2 * t))
    convert h using 1
    ring
  · unfold beltramiV
    have h := hexp2.const_mul (Real.sin x * Real.cos y)
    convert h using 1
    ring
  · have h := ((Real.hasDerivAt_cos x).mul_const (Real.cos y)).mul_const (Real.exp (-2 * t))
    convert h using 1
  · have h := ((Real.hasDerivAt_sin y).const_mul (-Real.sin x)).mul_const (Real.exp (-2 * t))
    convert h using 1
  · unfold beltramiP
    have hlin : HasDerivAt (fun x' : ℝ ↦ 2 * x') 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hcos : HasDerivAt (fun x' : ℝ ↦ Real.cos (2 * x') + Real.cos (2 * y))
        (-Real.sin (2 * x) * 2) x := by
      have hc : HasDerivAt (Real.cos ∘ fun x' : ℝ ↦ 2 * x') (-Real.sin (2 * x) * 2) x :=
        (Real.hasDerivAt_cos (2 * x)).comp x hlin
      exact hc.add_const (Real.cos (2 * y))
    have h := (hcos.const_mul (-(1 / 4 : ℝ))).mul_const (Real.exp (-4 * t))
    convert h using 1
    ring
  · unfold beltramiP
    have hlin : HasDerivAt (fun y' : ℝ ↦ 2 * y') 2 y := by
      simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
    have hcos : HasDerivAt (fun y' : ℝ ↦ Real.cos (2 * x) + Real.cos (2 * y'))
        (-Real.sin (2 * y) * 2) y := by
      have hc : HasDerivAt (Real.cos ∘ fun y' : ℝ ↦ 2 * y') (-Real.sin (2 * y) * 2) y :=
        (Real.hasDerivAt_cos (2 * y)).comp y hlin
      simpa using hc.const_add (Real.cos (2 * x))
    have h := (hcos.const_mul (-(1 / 4 : ℝ))).mul_const (Real.exp (-4 * t))
    convert h using 1
    ring
  · ring
  · unfold beltramiU beltramiV
    rw [hsin2x]
    calc 2 * Real.cos x * Real.sin y * Real.exp (-2 * t) +
          (-Real.cos x * Real.sin y * Real.exp (-2 * t) *
              (Real.sin x * Real.sin y * Real.exp (-2 * t)) +
            Real.sin x * Real.cos y * Real.exp (-2 * t) *
              (-Real.cos x * Real.cos y * Real.exp (-2 * t)))
        = 2 * Real.cos x * Real.sin y * Real.exp (-2 * t) -
            Real.sin x * Real.cos x * (Real.sin y ^ 2 + Real.cos y ^ 2) *
              (Real.exp (-2 * t) * Real.exp (-2 * t)) := by ring
      _ = 2 * Real.cos x * Real.sin y * Real.exp (-2 * t) -
            Real.sin x * Real.cos x * 1 * Real.exp (-4 * t) := by rw [hsc_y, hexp_eq]
      _ = -(1 / 2 * (2 * Real.sin x * Real.cos x) * Real.exp (-4 * t)) +
            (Real.cos x * Real.sin y * Real.exp (-2 * t) +
              Real.cos x * Real.sin y * Real.exp (-2 * t)) := by ring
  · unfold beltramiU beltramiV
    rw [hsin2y]
    calc -2 * Real.sin x * Real.cos y * Real.exp (-2 * t) +
          (-Real.cos x * Real.sin y * Real.exp (-2 * t) *
              (Real.cos x * Real.cos y * Real.exp (-2 * t)) +
            Real.sin x * Real.cos y * Real.exp (-2 * t) *
              (-Real.sin x * Real.sin y * Real.exp (-2 * t)))
        = -2 * Real.sin x * Real.cos y * Real.exp (-2 * t) -
            (Real.sin x ^ 2 + Real.cos x ^ 2) * Real.sin y * Real.cos y *
              (Real.exp (-2 * t) * Real.exp (-2 * t)) := by ring
      _ = -2 * Real.sin x * Real.cos y * Real.exp (-2 * t) -
            1 * Real.sin y * Real.cos y * Real.exp (-4 * t) := by rw [hsc_x, hexp_eq]
      _ = -(1 / 2 * (2 * Real.sin y * Real.cos y) * Real.exp (-4 * t)) +
            (-Real.sin x * Real.cos y * Real.exp (-2 * t) +
              -Real.sin x * Real.cos y * Real.exp (-2 * t)) := by ring

/-- Errata counterexample for the boundary condition typo in `manuscript.tex:890`: at `(x, y, t) =
(1, 0, 0)`, the initial condition `v(1, 0, 0) = sin(1) cos(0) = sin(1)` contradicts the printed
boundary formula `± cos(1) cos(0) e^0 = cos(1)` because `sin(1) ≠ cos(1)`. -/
theorem beltrami_boundary_typo_counterexample :
    beltramiV 1 0 0 ≠ Real.cos 1 * Real.cos 0 * Real.exp (-2 * (0 : ℝ)) := by
  rw [beltramiV]
  simp only [Real.cos_zero, mul_one, mul_zero, Real.exp_zero]
  intro h
  have hpos : (0 : ℝ) < 1 - Real.pi / 4 := by linarith [Real.pi_lt_four]
  have hsin_sub : Real.sin (1 - Real.pi / 4) =
      (Real.sin 1 - Real.cos 1) * (Real.sqrt 2 / 2) := by
    rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
    ring
  have hsin_pos : 0 < Real.sin (1 - Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_gt_three])
  rw [h, sub_self, zero_mul] at hsin_sub
  exact lt_irrefl (0 : ℝ) (hsin_sub ▸ hsin_pos)

end Papers.arxiv_2511_06614
