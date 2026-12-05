module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Arthur Theuer, Zhou Fang,
   Ankit Gupta, Mustafa Khammash, "Interpretable Neural Approximation of Stochastic Reaction
   Dynamics with Guaranteed Reliability", arXiv:2512.06294 (v1),
   https://arxiv.org/abs/2512.06294. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06294.KoopmanSpectral
public import Papers.arxiv_2512_06294.PureDegradationProcess
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# SDnet, P-SDnet, Spectral Identifiability, and Poisson Representation

Feedforward neural architectures (`MlpLayer`, `FeedforwardMLP`, `twoLayer24MLP`) built over
`TauCeti.Neuromanifold.MLPSpec`, the Spectral Decomposition-based network (`ComplexSDNet` and
`MatchedSDNet`, `eq:sdnet_main`, `eq:complex_decomposition_expanded_approx`), large-time limit
(`line 1108`), analytical time derivative (`line 1391`), exponential linear independence and
spectral identifiability (`line 244`), the Poisson Spectral Decomposition-based network
(`PoissonSDNet`, `eq:poisson_eq`, `eq:poisson_spectral_approx`, `eq:operator_on_poisson`) with the
4-step spectral Poisson proof (`eq:poisson_spectral`), and pure-degradation running-example checks
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_06294.MlpLayer`, `mlpSpec`, `FeedforwardMLP`, `mlpEval`, `twoLayer24MLP`:
  arbitrary-depth feedforward neural network wrapper over `TauCeti.Neuromanifold.MLPSpec`.
* `Papers.arxiv_2512_06294.ComplexSDNet`, `MatchedSDNet`, `ComplexSDNet.toMatched_eval`,
  `MatchedSDNet.toComplex_evalReal`, `ComplexSDNet.tendsto_atTop`, `ComplexSDNet.hasDerivAt_time`:
  complex and matched-real SDnet architectures, exact equivalence, steady-state limit, and time
  derivative.
* `Papers.arxiv_2512_06294.cexp_linearIndependent_Ici`, `linearIndependent_cexp_on_Ici`,
  `ComplexSDNet.identifiability`, `ComplexSDNet.identifiability_of_isReactionProcess`:
  linear independence of distinct exponentials on `[0, ∞)` and spectral identifiability.
* `Papers.arxiv_2512_06294.IsPoissonSolution`, `IsComplexPoissonSolution`, `PoissonSDNet`,
  `PoissonSDNet.complexGenerator_eval`, `PoissonSDNet.isComplexPoisson_of_eigenfunctions`,
  `IsReactionProcess.poisson_integrated_finite`, `IsReactionProcess.poisson_integrated_lhs_tendsto`,
  `poisson_integrated_rhs_tendsto`, `IsReactionProcess.poisson_spectral_limit`:
  Poisson equation, P-SDnet generator formula, and 4-step spectral Poisson proof.
* `Papers.arxiv_2512_06294.pureDegradation_eigenfunction_one`,
  `pureDegradation_eigenfunction_two`, `pureDegradation_koopman_one`,
  `pureDegradation_koopman_two`, `pureDegradationSecondMomentSDNet`,
  `pureDegradation_secondMoment_sdnet`, `pureDegradation_poisson_secondMoment`:
  running-example eigenfunction, Koopman, SDnet, and P-SDnet verifications.

## Source correspondence

* `main_out.tex` (`arXiv:2512.06294v1`):
  Results (lines 236–245), Methods (lines 440–454, 498), Supplementary Section 3
  (`supp_section:sdnet`, lines 1019–1222), line 1391, Supplementary Section 5.2
  (`eq:operator_on_poisson`, line 1657), and Appendix A.1 (lines 2039–2105).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06294

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

section SDNetArchitecture

open Matrix

/-- Single affine-plus-activation layer of a feedforward neural network from `ℝ^dIn` to
`ℝ^dOut`, matching one transition of `TauCeti.Neuromanifold.MLPSpec`. -/
structure MlpLayer (dIn dOut : ℕ) where
  /-- Weight matrix `W ∈ ℝ^{dOut × dIn}`. -/
  weight : Matrix (Fin dOut) (Fin dIn) ℝ
  /-- Bias vector `b ∈ ℝ^{dOut}`. -/
  bias : Fin dOut → ℝ
  /-- Coordinatewise scalar activation function (`id` on the final affine layer). -/
  activation : ℝ → ℝ

/-- Coordinatewise layer forward evaluation `x ↦ σ(W x + b)`. -/
def MlpLayer.eval {dIn dOut : ℕ} (layer : MlpLayer dIn dOut) (x : Fin dIn → ℝ) :
    Fin dOut → ℝ :=
  fun i ↦ layer.activation ((layer.weight *ᵥ x) i + layer.bias i)

theorem MlpLayer.eval_def {dIn dOut : ℕ} (layer : MlpLayer dIn dOut) (x : Fin dIn → ℝ) :
    layer.eval x = fun i ↦ layer.activation ((layer.weight *ᵥ x) i + layer.bias i) := by rfl

@[simp]
theorem MlpLayer.eval_apply {dIn dOut : ℕ} (layer : MlpLayer dIn dOut) (x : Fin dIn → ℝ)
    (i : Fin dOut) :
    layer.eval x i = layer.activation ((layer.weight *ᵥ x) i + layer.bias i) := by rfl

/-- Canonical `TauCeti.Neuromanifold.MLPSpec` of depth `numHidden + 1` with input width `dIn`,
output width `dOut`, hidden widths `hiddenWidth`, and hidden activations `hiddenActivation`. -/
def mlpSpec (dIn dOut numHidden : ℕ) (hiddenWidth : Fin numHidden → ℕ)
    (hiddenActivation : Fin numHidden → ℝ → ℝ) :
    TauCeti.Neuromanifold.MLPSpec ℝ (numHidden + 1) where
  width := Fin.cons dIn (Fin.snoc hiddenWidth dOut)
  activation := hiddenActivation

theorem mlpSpec_def (dIn dOut numHidden : ℕ) (hiddenWidth : Fin numHidden → ℕ)
    (hiddenActivation : Fin numHidden → ℝ → ℝ) :
    mlpSpec dIn dOut numHidden hiddenWidth hiddenActivation =
      { width := Fin.cons dIn (Fin.snoc hiddenWidth dOut), activation := hiddenActivation } := by
  rfl

@[simp]
theorem mlpSpec_width_zero (dIn dOut numHidden : ℕ) (hiddenWidth : Fin numHidden → ℕ)
    (hiddenActivation : Fin numHidden → ℝ → ℝ) :
    (mlpSpec dIn dOut numHidden hiddenWidth hiddenActivation).width 0 = dIn := by
  simp [mlpSpec]

@[simp]
theorem mlpSpec_width_last (dIn dOut numHidden : ℕ) (hiddenWidth : Fin numHidden → ℕ)
    (hiddenActivation : Fin numHidden → ℝ → ℝ) :
    (mlpSpec dIn dOut numHidden hiddenWidth hiddenActivation).width (Fin.last (numHidden + 1)) =
      dOut := by
  dsimp only [mlpSpec]
  rw [← Fin.succ_last numHidden, Fin.cons_succ, Fin.snoc_last]

/-- Arbitrary-depth, arbitrary-width feedforward neural network carrier from `ℝ^dIn` to
`ℝ^dOut`, backed directly by `TauCeti.Neuromanifold.MLPSpec`. -/
structure FeedforwardMLP (dIn dOut : ℕ) where
  /-- Number of hidden layers (total affine layers is `numHidden + 1`). -/
  numHidden : ℕ
  /-- Hidden layer widths. -/
  hiddenWidth : Fin numHidden → ℕ
  /-- Hidden layer scalar activations. -/
  hiddenActivation : Fin numHidden → ℝ → ℝ
  /-- Weight matrices and bias vectors for all `numHidden + 1` layers. -/
  params : (mlpSpec dIn dOut numHidden hiddenWidth hiddenActivation).Parameters

/-- Underlying `TauCeti.Neuromanifold.MLPSpec` of a `FeedforwardMLP`. -/
abbrev FeedforwardMLP.spec {dIn dOut : ℕ} (mlp : FeedforwardMLP dIn dOut) :
    TauCeti.Neuromanifold.MLPSpec ℝ (mlp.numHidden + 1) :=
  mlpSpec dIn dOut mlp.numHidden mlp.hiddenWidth mlp.hiddenActivation

/-- Extract the `i`-th `MlpLayer` of a `FeedforwardMLP`. -/
def FeedforwardMLP.layer {dIn dOut : ℕ} (mlp : FeedforwardMLP dIn dOut)
    (i : Fin (mlp.numHidden + 1)) :
    MlpLayer (mlp.spec.width i.castSucc) (mlp.spec.width i.succ) where
  weight := (mlp.params i).1
  bias := (mlp.params i).2
  activation := mlp.spec.layerActivation i

/-- Forward evaluation of a `FeedforwardMLP` via `TauCeti.Neuromanifold.MLPSpec.realize`. -/
def mlpEval {dIn dOut : ℕ} (mlp : FeedforwardMLP dIn dOut) (x : Fin dIn → ℝ) :
    Fin dOut → ℝ :=
  fun j ↦ mlp.spec.realize mlp.params
    (fun i ↦ x (i.cast (mlpSpec_width_zero dIn dOut mlp.numHidden mlp.hiddenWidth
      mlp.hiddenActivation)))
    (j.cast (mlpSpec_width_last dIn dOut mlp.numHidden mlp.hiddenWidth
      mlp.hiddenActivation).symm)

theorem mlpEval_def {dIn dOut : ℕ} (mlp : FeedforwardMLP dIn dOut) (x : Fin dIn → ℝ) :
    mlpEval mlp x = fun j ↦ mlp.spec.realize mlp.params
      (fun i ↦ x (i.cast (mlpSpec_width_zero dIn dOut mlp.numHidden mlp.hiddenWidth
        mlp.hiddenActivation)))
      (j.cast (mlpSpec_width_last dIn dOut mlp.numHidden mlp.hiddenWidth
        mlp.hiddenActivation).symm) := by rfl

/-- Each prefix step of `TauCeti.Neuromanifold.MLPSpec.evalPrefix` coincides with `MlpLayer.eval`
on the extracted layer. -/
theorem FeedforwardMLP.evalPrefix_succ_eq_layer_eval {dIn dOut : ℕ}
    (mlp : FeedforwardMLP dIn dOut) (x : Fin (mlp.spec.width 0) → ℝ)
    (i : Fin (mlp.numHidden + 1)) :
    mlp.spec.evalPrefix mlp.params x i.succ =
      (mlp.layer i).eval (mlp.spec.evalPrefix mlp.params x i.castSucc) := by
  ext j
  rw [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ, MlpLayer.eval_apply]
  rfl

/-- Constructor for the 2-hidden-layer, width-24 `Real.tanh` feedforward neural network used for
SDnet eigenfunction approximation. -/
noncomputable def twoLayer24MLP (N r : ℕ)
    (params : (mlpSpec N (2 * r) 2 ![24, 24] (fun _ ↦ Real.tanh)).Parameters) :
    FeedforwardMLP N (2 * r) where
  numHidden := 2
  hiddenWidth := ![24, 24]
  hiddenActivation := fun _ ↦ Real.tanh
  params := params

/-- Complex Spectral Decomposition-based network (`ComplexSDNet`, `eq:sdnet_main` and
`eq:complex_decomposition_expanded_approx`) with stationary mean `uStat`, decay-mode components
`(a_ℓ, b_ℓ)`, output coordinates `(g_ℓ, h_ℓ)`, and eigenfunction surrogate `(phiRe_ℓ, phiIm_ℓ)`. -/
structure ComplexSDNet (N r : ℕ) where
  /-- Stationary mean estimate `Û(f)`. -/
  uStat : ℝ
  /-- Real part `â_ℓ` of each decay mode `σ̂_ℓ = â_ℓ + i b̂_ℓ`. -/
  a : Fin r → ℝ
  /-- Imaginary part `b̂_ℓ` of each decay mode `σ̂_ℓ = â_ℓ + i b̂_ℓ`. -/
  b : Fin r → ℝ
  /-- Real part `ĝ_ℓ(f)` of each coordinate `γ̂_ℓ(f) = ĝ_ℓ(f) + i ĥ_ℓ(f)`. -/
  g : Fin r → ℝ
  /-- Imaginary part `ĥ_ℓ(f)` of each coordinate `γ̂_ℓ(f) = ĝ_ℓ(f) + i ĥ_ℓ(f)`. -/
  h : Fin r → ℝ
  /-- Real part `ĉ_ℓ(x)` of each eigenfunction surrogate `φ̂_ℓ(x) = ĉ_ℓ(x) + i d̂_ℓ(x)`. -/
  phiRe : Fin r → (Fin N → ℕ) → ℝ
  /-- Imaginary part `d̂_ℓ(x)` of each eigenfunction surrogate `φ̂_ℓ(x) = ĉ_ℓ(x) + i d̂_ℓ(x)`. -/
  phiIm : Fin r → (Fin N → ℕ) → ℝ

/-- Instantiate a `ComplexSDNet` whose eigenfunction surrogate `(phiRe, phiIm)` is computed by a
`FeedforwardMLP` with `2 * r` outputs. -/
def ComplexSDNet.ofMLP {N r : ℕ} (uStat : ℝ) (a b g h : Fin r → ℝ)
    (mlp : FeedforwardMLP N (2 * r)) : ComplexSDNet N r where
  uStat := uStat
  a := a
  b := b
  g := g
  h := h
  phiRe ℓ x := mlpEval mlp (fun i ↦ (x i : ℝ)) ⟨ℓ.val, by omega⟩
  phiIm ℓ x := mlpEval mlp (fun i ↦ (x i : ℝ)) ⟨r + ℓ.val, by omega⟩

/-- Complex decay mode `σ̂_ℓ = â_ℓ + i b̂_ℓ`. -/
def ComplexSDNet.sigma {N r : ℕ} (sd : ComplexSDNet N r) (ℓ : Fin r) : ℂ :=
  (sd.a ℓ : ℂ) + (sd.b ℓ : ℂ) * Complex.I

theorem ComplexSDNet.sigma_def {N r : ℕ} (sd : ComplexSDNet N r) (ℓ : Fin r) :
    sd.sigma ℓ = (sd.a ℓ : ℂ) + (sd.b ℓ : ℂ) * Complex.I := by rfl

@[simp]
theorem ComplexSDNet.sigma_re {N r : ℕ} (sd : ComplexSDNet N r) (ℓ : Fin r) :
    (sd.sigma ℓ).re = sd.a ℓ := by simp [ComplexSDNet.sigma]

@[simp]
theorem ComplexSDNet.sigma_im {N r : ℕ} (sd : ComplexSDNet N r) (ℓ : Fin r) :
    (sd.sigma ℓ).im = sd.b ℓ := by simp [ComplexSDNet.sigma]

/-- Complex coordinate `γ̂_ℓ(f) = ĝ_ℓ(f) + i ĥ_ℓ(f)`. -/
def ComplexSDNet.gamma {N r : ℕ} (sd : ComplexSDNet N r) (ℓ : Fin r) : ℂ :=
  (sd.g ℓ : ℂ) + (sd.h ℓ : ℂ) * Complex.I

theorem ComplexSDNet.gamma_def {N r : ℕ} (sd : ComplexSDNet N r) (ℓ : Fin r) :
    sd.gamma ℓ = (sd.g ℓ : ℂ) + (sd.h ℓ : ℂ) * Complex.I := by rfl

/-- Complex eigenfunction surrogate `φ̂_ℓ(x) = ĉ_ℓ(x) + i d̂_ℓ(x)`. -/
def ComplexSDNet.phi {N r : ℕ} (sd : ComplexSDNet N r) (ℓ : Fin r) (x : Fin N → ℕ) : ℂ :=
  (sd.phiRe ℓ x : ℂ) + (sd.phiIm ℓ x : ℂ) * Complex.I

theorem ComplexSDNet.phi_def {N r : ℕ} (sd : ComplexSDNet N r) (ℓ : Fin r) :
    sd.phi ℓ = fun x ↦ (sd.phiRe ℓ x : ℂ) + (sd.phiIm ℓ x : ℂ) * Complex.I := by rfl

@[simp]
theorem ComplexSDNet.phi_apply {N r : ℕ} (sd : ComplexSDNet N r) (ℓ : Fin r) (x : Fin N → ℕ) :
    sd.phi ℓ x = (sd.phiRe ℓ x : ℂ) + (sd.phiIm ℓ x : ℂ) * Complex.I := by rfl

/-- Complex evaluation `Û_η(x, f, t) = Û(f) + ∑_ℓ e^{-σ̂_ℓ t} γ̂_ℓ(f) φ̂_ℓ(x)`
(`eq:complex_decomposition_expanded_approx`). -/
noncomputable def ComplexSDNet.eval {N r : ℕ} (sd : ComplexSDNet N r)
    (x : Fin N → ℕ) (t : ℝ) : ℂ :=
  (sd.uStat : ℂ) + ∑ ℓ : Fin r, spectralTerm (sd.sigma ℓ) (sd.gamma ℓ) (sd.phi ℓ) x t

theorem ComplexSDNet.eval_def {N r : ℕ} (sd : ComplexSDNet N r) (x : Fin N → ℕ) (t : ℝ) :
    sd.eval x t =
      (sd.uStat : ℂ) + ∑ ℓ : Fin r, spectralTerm (sd.sigma ℓ) (sd.gamma ℓ) (sd.phi ℓ) x t := by
  rfl

/-- Real-valued prediction `Re(Û_η(x, f, t))` of `ComplexSDNet`. -/
noncomputable def ComplexSDNet.evalReal {N r : ℕ} (sd : ComplexSDNet N r)
    (x : Fin N → ℕ) (t : ℝ) : ℝ :=
  (sd.eval x t).re

theorem ComplexSDNet.evalReal_def {N r : ℕ} (sd : ComplexSDNet N r)
    (x : Fin N → ℕ) (t : ℝ) :
    sd.evalReal x t = (sd.eval x t).re := by rfl

/-- Trigonometric expansion of `ComplexSDNet.evalReal`. -/
theorem ComplexSDNet.evalReal_eq {N r : ℕ} (sd : ComplexSDNet N r)
    (x : Fin N → ℕ) (t : ℝ) :
    sd.evalReal x t = sd.uStat + ∑ ℓ : Fin r, Real.exp (-sd.a ℓ * t) *
      (sd.g ℓ * (sd.phiRe ℓ x * Real.cos (sd.b ℓ * t) +
        sd.phiIm ℓ x * Real.sin (sd.b ℓ * t)) +
        sd.h ℓ * (sd.phiRe ℓ x * Real.sin (sd.b ℓ * t) -
          sd.phiIm ℓ x * Real.cos (sd.b ℓ * t))) := by
  rw [ComplexSDNet.evalReal_def, ComplexSDNet.eval_def, Complex.add_re, Complex.ofReal_re,
    Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [ComplexSDNet.sigma_def, ComplexSDNet.gamma_def, ComplexSDNet.phi_def]
  exact spectralTerm_re (sd.a ℓ) (sd.b ℓ) (sd.g ℓ) (sd.h ℓ) (sd.phiRe ℓ) (sd.phiIm ℓ) x t

/-- Matched Spectral Decomposition-based network (`MatchedSDNet`, `eq:real_decomposition_expanded`)
pairing conjugate spectral modes to yield real-valued outputs directly. -/
structure MatchedSDNet (N r : ℕ) where
  /-- Stationary mean estimate `Û(f)`. -/
  uStat : ℝ
  /-- Decay-mode real parts `â_m`. -/
  a : Fin r → ℝ
  /-- Decay-mode imaginary parts `b̂_m`. -/
  b : Fin r → ℝ
  /-- Paired coordinate real parts `ĝ_m(f)`. -/
  g : Fin r → ℝ
  /-- Paired coordinate imaginary parts `ĥ_m(f)`. -/
  h : Fin r → ℝ
  /-- Eigenfunction real parts `ĉ_m(x)`. -/
  phiRe : Fin r → (Fin N → ℕ) → ℝ
  /-- Eigenfunction imaginary parts `d̂_m(x)`. -/
  phiIm : Fin r → (Fin N → ℕ) → ℝ

/-- Real-valued forward evaluation of `MatchedSDNet` (`eq:real_decomposition_expanded`). -/
noncomputable def MatchedSDNet.eval {N r : ℕ} (msd : MatchedSDNet N r)
    (x : Fin N → ℕ) (t : ℝ) : ℝ :=
  msd.uStat + 2 * ∑ m : Fin r, Real.exp (-msd.a m * t) *
    (msd.g m * (msd.phiRe m x * Real.cos (msd.b m * t) +
      msd.phiIm m x * Real.sin (msd.b m * t)) +
      msd.h m * (msd.phiRe m x * Real.sin (msd.b m * t) -
        msd.phiIm m x * Real.cos (msd.b m * t)))

theorem MatchedSDNet.eval_def {N r : ℕ} (msd : MatchedSDNet N r)
    (x : Fin N → ℕ) (t : ℝ) :
    msd.eval x t = msd.uStat + 2 * ∑ m : Fin r, Real.exp (-msd.a m * t) *
      (msd.g m * (msd.phiRe m x * Real.cos (msd.b m * t) +
        msd.phiIm m x * Real.sin (msd.b m * t)) +
        msd.h m * (msd.phiRe m x * Real.sin (msd.b m * t) -
          msd.phiIm m x * Real.cos (msd.b m * t))) := by rfl

/-- Convert a `ComplexSDNet` into an equivalent `MatchedSDNet` by halving `(g, h)`. -/
noncomputable def ComplexSDNet.toMatched {N r : ℕ} (sd : ComplexSDNet N r) :
    MatchedSDNet N r where
  uStat := sd.uStat
  a := sd.a
  b := sd.b
  g := fun ℓ ↦ sd.g ℓ / 2
  h := fun ℓ ↦ sd.h ℓ / 2
  phiRe := sd.phiRe
  phiIm := sd.phiIm

/-- Exact equivalence between `ComplexSDNet.evalReal` and `MatchedSDNet.eval` under `toMatched`. -/
theorem ComplexSDNet.toMatched_eval {N r : ℕ} (sd : ComplexSDNet N r)
    (x : Fin N → ℕ) (t : ℝ) :
    sd.toMatched.eval x t = sd.evalReal x t := by
  rw [MatchedSDNet.eval_def, ComplexSDNet.evalReal_eq]
  simp only [ComplexSDNet.toMatched, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- Convert a `MatchedSDNet` into an equivalent `ComplexSDNet` by doubling `(g, h)`. -/
def MatchedSDNet.toComplex {N r : ℕ} (msd : MatchedSDNet N r) : ComplexSDNet N r where
  uStat := msd.uStat
  a := msd.a
  b := msd.b
  g := fun m ↦ 2 * msd.g m
  h := fun m ↦ 2 * msd.h m
  phiRe := msd.phiRe
  phiIm := msd.phiIm

@[simp]
theorem MatchedSDNet.toComplex_a {N r : ℕ} (msd : MatchedSDNet N r) :
    msd.toComplex.a = msd.a := by rfl

/-- Exact equivalence between `MatchedSDNet.eval` and `ComplexSDNet.evalReal` under `toComplex`. -/
theorem MatchedSDNet.toComplex_evalReal {N r : ℕ} (msd : MatchedSDNet N r)
    (x : Fin N → ℕ) (t : ℝ) :
    msd.toComplex.evalReal x t = msd.eval x t := by
  rw [ComplexSDNet.evalReal_eq, MatchedSDNet.eval_def]
  simp only [MatchedSDNet.toComplex, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma tendsto_cexp_neg_mul_zero {σ : ℂ} (hσ : 0 < σ.re) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-σ * (t : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun t : ℝ ↦ ‖Complex.exp (-σ * (t : ℂ))‖) =
      fun t : ℝ ↦ Real.exp ((-σ.re) * t) := funext fun t ↦ by rw [Complex.norm_exp]; simp
  rw [hnorm]
  exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hσ) tendsto_id)

/-- Large-time convergence `lim_{t → ∞} Û_η(x, f, t) = Û(f)` whenever every decay rate satisfies
`0 < â_ℓ`. -/
theorem ComplexSDNet.tendsto_atTop {N r : ℕ} (sd : ComplexSDNet N r)
    (ha : ∀ ℓ : Fin r, 0 < sd.a ℓ) (x : Fin N → ℕ) :
    Tendsto (fun t ↦ sd.eval x t) atTop (𝓝 (sd.uStat : ℂ)) := by
  have hsum : Tendsto (fun t : ℝ ↦ ∑ ℓ : Fin r,
      spectralTerm (sd.sigma ℓ) (sd.gamma ℓ) (sd.phi ℓ) x t) atTop (𝓝 0) := by
    have hterm : ∀ ℓ ∈ (Finset.univ : Finset (Fin r)),
        Tendsto (fun t : ℝ ↦ spectralTerm (sd.sigma ℓ) (sd.gamma ℓ) (sd.phi ℓ) x t)
          atTop (𝓝 0) := fun ℓ _ ↦ by
      have he : Tendsto (fun t : ℝ ↦ Complex.exp (-sd.sigma ℓ * (t : ℂ))) atTop (𝓝 0) :=
        tendsto_cexp_neg_mul_zero (by simp [ha ℓ])
      have he' := (he.mul_const (sd.gamma ℓ)).mul_const (sd.phi ℓ x)
      simpa only [zero_mul, spectralTerm_apply] using he'
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ hterm
  simpa [ComplexSDNet.eval_def] using tendsto_const_nhds.add hsum

/-- Large-time convergence of `ComplexSDNet.evalReal` to `sd.uStat`. -/
theorem ComplexSDNet.evalReal_tendsto_atTop {N r : ℕ} (sd : ComplexSDNet N r)
    (ha : ∀ ℓ : Fin r, 0 < sd.a ℓ) (x : Fin N → ℕ) :
    Tendsto (fun t ↦ sd.evalReal x t) atTop (𝓝 sd.uStat) :=
  (Complex.continuous_re.continuousAt.tendsto.comp (sd.tendsto_atTop ha x)).congr
    fun t ↦ (sd.evalReal_def x t).symm

/-- Large-time convergence of `MatchedSDNet.eval` to `msd.uStat`. -/
theorem MatchedSDNet.tendsto_atTop {N r : ℕ} (msd : MatchedSDNet N r)
    (ha : ∀ m : Fin r, 0 < msd.a m) (x : Fin N → ℕ) :
    Tendsto (fun t ↦ msd.eval x t) atTop (𝓝 msd.uStat) := by
  have ha' : ∀ m : Fin r, 0 < msd.toComplex.a m := ha
  exact (msd.toComplex.evalReal_tendsto_atTop ha' x).congr fun t ↦ msd.toComplex_evalReal x t

/-- Analytical time derivative of `ComplexSDNet.eval`:
`∂/∂t Û_η(x, f, t) = -∑_ℓ e^{-σ̂_ℓ t} σ̂_ℓ γ̂_ℓ(f) φ̂_ℓ(x)`. -/
theorem ComplexSDNet.hasDerivAt_time {N r : ℕ} (sd : ComplexSDNet N r)
    (x : Fin N → ℕ) (t : ℝ) :
    HasDerivAt (fun τ ↦ sd.eval x τ)
      (-∑ ℓ : Fin r, Complex.exp (-sd.sigma ℓ * (t : ℂ)) *
        sd.sigma ℓ * sd.gamma ℓ * sd.phi ℓ x) t := by
  have hterm : ∀ ℓ ∈ (Finset.univ : Finset (Fin r)),
      HasDerivAt (fun τ ↦ spectralTerm (sd.sigma ℓ) (sd.gamma ℓ) (sd.phi ℓ) x τ)
        (-(Complex.exp (-sd.sigma ℓ * (t : ℂ)) *
          sd.sigma ℓ * sd.gamma ℓ * sd.phi ℓ x)) t := fun ℓ _ ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -sd.sigma ℓ * (τ : ℂ)) (-sd.sigma ℓ * 1) t :=
      ((hasDerivAt_id t).ofReal_comp).const_mul (-sd.sigma ℓ)
    refine (((hlin.cexp).mul_const (sd.gamma ℓ)).mul_const (sd.phi ℓ x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by simp [spectralTerm_apply]) |>.congr_deriv (by ring)
  exact ((hasDerivAt_const t (sd.uStat : ℂ)).add (HasDerivAt.sum hterm)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ by simp [ComplexSDNet.eval_def])
    |>.congr_deriv (by simp [Finset.sum_neg_distrib])

private lemma exp_linearIndependent_Ici_finset :
    ∀ (s : Finset ℂ) (c : ℂ → ℂ),
      (∀ t : ℝ, 0 ≤ t → ∑ μ ∈ s, c μ * Complex.exp (μ * (t : ℂ)) = 0) →
      ∀ μ ∈ s, c μ = 0 := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro c _ μ hμ; simp at hμ
  | @insert μ₀ s hμ₀ ih =>
    intro c hsum
    let g : ℝ → ℂ := fun t ↦ c μ₀ + ∑ μ ∈ s, c μ * Complex.exp ((μ - μ₀) * (t : ℂ))
    have hg_zero : ∀ t : ℝ, 0 ≤ t → g t = 0 := fun t ht ↦ by
      have ht_sum := hsum t ht
      rw [Finset.sum_insert hμ₀] at ht_sum
      have hmul := congr_arg (fun z ↦ Complex.exp (-μ₀ * (t : ℂ)) * z) ht_sum
      simp only [mul_zero, mul_add, Finset.mul_sum] at hmul
      have h0 : Complex.exp (-μ₀ * (t : ℂ)) * (c μ₀ * Complex.exp (μ₀ * (t : ℂ))) = c μ₀ := by
        rw [mul_left_comm, ← Complex.exp_add]
        have harg : -μ₀ * (t : ℂ) + μ₀ * (t : ℂ) = 0 := by ring
        rw [harg, Complex.exp_zero, mul_one]
      have hterm : ∀ μ ∈ s, Complex.exp (-μ₀ * (t : ℂ)) * (c μ * Complex.exp (μ * (t : ℂ))) =
          c μ * Complex.exp ((μ - μ₀) * (t : ℂ)) := fun μ _ ↦ by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
      rw [h0, Finset.sum_congr rfl hterm] at hmul
      exact hmul
    have hg_deriv_sum : ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt g
          (∑ μ ∈ s, (c μ * (μ - μ₀)) * Complex.exp ((μ - μ₀) * (t : ℂ))) (Set.Ici 0) t := by
      intro t _
      have hterm : ∀ μ ∈ s, HasDerivWithinAt
          (fun τ : ℝ ↦ c μ * Complex.exp ((μ - μ₀) * (τ : ℂ)))
          ((c μ * (μ - μ₀)) * Complex.exp ((μ - μ₀) * (t : ℂ))) (Set.Ici 0) t := fun μ _ ↦ by
        have hlin : HasDerivWithinAt (fun τ : ℝ ↦ (μ - μ₀) * (τ : ℂ))
            ((μ - μ₀) * 1) (Set.Ici 0) t :=
          ((hasDerivWithinAt_id t (Set.Ici 0)).ofReal_comp).const_mul (μ - μ₀)
        convert (hlin.cexp).const_mul (c μ) using 1; ring
      have hsum_d := ((hasDerivWithinAt_const t (Set.Ici 0) (c μ₀)).add
        (HasDerivWithinAt.sum hterm)).congr_deriv (zero_add _)
      exact hsum_d.congr (fun τ _ ↦ by simp [g]) (by simp [g])
    have hderiv_eq : ∀ t : ℝ, 0 ≤ t →
        ∑ μ ∈ s, (c μ * (μ - μ₀)) * Complex.exp (μ * (t : ℂ)) = 0 := fun t ht ↦ by
      have hd0 : HasDerivWithinAt g 0 (Set.Ici 0) t :=
        (hasDerivWithinAt_const t (Set.Ici 0) (0 : ℂ)).congr hg_zero (hg_zero t ht)
      have hzero : ∑ μ ∈ s, (c μ * (μ - μ₀)) * Complex.exp ((μ - μ₀) * (t : ℂ)) = 0 :=
        ((hg_deriv_sum t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans
          (hd0.derivWithin (uniqueDiffOn_Ici 0 t ht))
      have hfactor : ∑ μ ∈ s, (c μ * (μ - μ₀)) * Complex.exp ((μ - μ₀) * (t : ℂ)) =
          Complex.exp (-μ₀ * (t : ℂ)) *
            ∑ μ ∈ s, (c μ * (μ - μ₀)) * Complex.exp (μ * (t : ℂ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
      rw [hfactor] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (Complex.exp_ne_zero _)
    have hc_tail : ∀ μ ∈ s, c μ = 0 := fun μ hμ ↦
      (mul_eq_zero.mp (ih (fun ν ↦ c ν * (ν - μ₀)) hderiv_eq μ hμ)).resolve_right
        (sub_ne_zero.mpr fun hEq ↦ hμ₀ (hEq ▸ hμ))
    intro μ hμ
    rcases Finset.mem_insert.mp hμ with rfl | hμs
    · have h0 := hsum 0 le_rfl
      rw [Finset.sum_insert hμ₀] at h0
      have hrest : ∑ ν ∈ s, c ν * Complex.exp (ν * ((0 : ℝ) : ℂ)) = 0 :=
        Finset.sum_eq_zero fun ν hν ↦ by simp [hc_tail ν hν]
      rwa [hrest, add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h0
    · exact hc_tail μ hμs

/-- Linear independence of exponential functions `{t ↦ exp(μ_ℓ t)}` on `[0, ∞)` for pairwise
distinct exponents `μ : Fin r → ℂ`. -/
theorem cexp_linearIndependent_Ici {r : ℕ} (μ : Fin r → ℂ) (hμ : Function.Injective μ)
    (c : Fin r → ℂ)
    (hsum : ∀ t : ℝ, 0 ≤ t → ∑ ℓ : Fin r, c ℓ * Complex.exp (μ ℓ * (t : ℂ)) = 0) :
    ∀ ℓ : Fin r, c ℓ = 0 := by
  classical
  let c' : ℂ → ℂ := fun ν ↦ ∑ ℓ ∈ Finset.univ.filter (fun ℓ ↦ μ ℓ = ν), c ℓ
  have hc'_at : ∀ ℓ : Fin r, c' (μ ℓ) = c ℓ := fun ℓ ↦ by
    dsimp only [c']
    have hfilt : Finset.univ.filter (fun j ↦ μ j = μ ℓ) = {ℓ} := by
      ext j; simp [hμ.eq_iff]
    rw [hfilt, Finset.sum_singleton]
  have hsum' : ∀ t : ℝ, 0 ≤ t →
      ∑ ν ∈ Finset.univ.image μ, c' ν * Complex.exp (ν * (t : ℂ)) = 0 := fun t ht ↦ by
    rw [Finset.sum_image (fun i _ j _ h ↦ hμ h)]
    calc ∑ ℓ : Fin r, c' (μ ℓ) * Complex.exp (μ ℓ * (t : ℂ))
        = ∑ ℓ : Fin r, c ℓ * Complex.exp (μ ℓ * (t : ℂ)) :=
          Finset.sum_congr rfl fun ℓ _ ↦ by rw [hc'_at ℓ]
      _ = 0 := hsum t ht
  intro ℓ
  rw [← hc'_at ℓ]
  exact exp_linearIndependent_Ici_finset (Finset.univ.image μ) c' hsum' (μ ℓ)
    (Finset.mem_image_of_mem _ (Finset.mem_univ ℓ))

/-- `LinearIndependent ℂ` form of exponential linear independence on `Set.Ici (0 : ℝ)`. -/
theorem linearIndependent_cexp_on_Ici {r : ℕ} (μ : Fin r → ℂ) (hμ : Function.Injective μ) :
    LinearIndependent ℂ (fun (ℓ : Fin r) (t : Set.Ici (0 : ℝ)) ↦
      Complex.exp (μ ℓ * (t.1 : ℂ))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc ℓ
  refine cexp_linearIndependent_Ici μ hμ c (fun t ht ↦ ?_) ℓ
  simpa [mul_comm (c _)] using congr_fun hc ⟨t, ht⟩

private lemma complexGenerator_sdnet_eval {N M r : ℕ} (net : StochasticReactionNetwork N M)
    (sd : ComplexSDNet N r) (x : Fin N → ℕ) (t : ℝ) :
    net.complexGenerator (fun y ↦ sd.eval y t) x =
      ∑ ℓ : Fin r, Complex.exp (-sd.sigma ℓ * (t : ℂ)) * sd.gamma ℓ *
        net.complexGenerator (sd.phi ℓ) x := by
  rw [StochasticReactionNetwork.complexGenerator_apply]
  have hterm : ∀ k : Fin M, (net.propensity k x : ℂ) *
      shiftDiff (net.stoich k) (fun y ↦ sd.eval y t) x =
      ∑ ℓ : Fin r, (net.propensity k x : ℂ) * (Complex.exp (-sd.sigma ℓ * (t : ℂ)) *
        sd.gamma ℓ * shiftDiff (net.stoich k) (sd.phi ℓ) x) := fun k ↦ by
    simp only [ComplexSDNet.eval_def, shiftDiff_apply, spectralTerm_apply,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [StochasticReactionNetwork.complexGenerator_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Spectral Identifiability: if `sd` has pairwise distinct decay modes `σ̂_ℓ` and nonzero
coordinates `γ̂_ℓ ≠ 0`, and `sd.eval x t` matches a complex solution of the Kolmogorov backward
equation on `[0, ∞)`, then `(sd.phi ℓ, -sd.sigma ℓ)` are exact eigenfunctions and eigenvalues
of `𝔸`. -/
theorem ComplexSDNet.identifiability {N M r : ℕ} (net : StochasticReactionNetwork N M)
    (sd : ComplexSDNet N r) (U : (Fin N → ℕ) → ℝ → ℂ)
    (hσ : Function.Injective sd.sigma) (hγ : ∀ ℓ : Fin r, sd.gamma ℓ ≠ 0)
    (hmatch : ∀ x t, 0 ≤ t → sd.eval x t = U x t)
    (hkbe : ∀ x t, 0 ≤ t →
      HasDerivWithinAt (fun τ ↦ U x τ) (net.complexGenerator (fun y ↦ U y t) x) (Set.Ici 0) t) :
    ∀ ℓ x, net.complexGenerator (sd.phi ℓ) x = (-sd.sigma ℓ) * sd.phi ℓ x := by
  intro ℓ x
  have hvanish : ∀ t : ℝ, 0 ≤ t →
      ∑ j : Fin r,
        (sd.gamma j * (net.complexGenerator (sd.phi j) x + sd.sigma j * sd.phi j x)) *
        Complex.exp (-sd.sigma j * (t : ℂ)) = 0 := fun t ht ↦ by
    have hd1 : HasDerivWithinAt (fun τ ↦ sd.eval x τ)
        (-∑ j : Fin r, Complex.exp (-sd.sigma j * (t : ℂ)) *
          sd.sigma j * sd.gamma j * sd.phi j x) (Set.Ici 0) t :=
      (sd.hasDerivAt_time x t).hasDerivWithinAt
    have hd2 : HasDerivWithinAt (fun τ ↦ sd.eval x τ)
        (net.complexGenerator (fun y ↦ sd.eval y t) x) (Set.Ici 0) t := by
      have hgen_eq : net.complexGenerator (fun y ↦ sd.eval y t) x =
          net.complexGenerator (fun y ↦ U y t) x := by
        simp only [StochasticReactionNetwork.complexGenerator_apply, shiftDiff_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hmatch _ t ht, hmatch x t ht]
      rw [hgen_eq]
      exact (hkbe x t ht).congr (fun τ hτ ↦ hmatch x τ hτ) (hmatch x t ht)
    have hderiv_eq :
        net.complexGenerator (fun y ↦ sd.eval y t) x =
          -∑ j : Fin r, Complex.exp (-sd.sigma j * (t : ℂ)) *
            sd.sigma j * sd.gamma j * sd.phi j x :=
      (hd2.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans
        (hd1.derivWithin (uniqueDiffOn_Ici 0 t ht))
    rw [complexGenerator_sdnet_eval] at hderiv_eq
    have hdiff := sub_eq_zero.mpr hderiv_eq
    rw [sub_neg_eq_add, ← Finset.sum_add_distrib] at hdiff
    exact (hdiff.symm.trans (Finset.sum_congr rfl fun j _ ↦ by ring)).symm
  have hinj_neg : Function.Injective (fun j ↦ -sd.sigma j) := fun _ _ h ↦ hσ (neg_inj.mp h)
  have hcoeff := cexp_linearIndependent_Ici (fun j ↦ -sd.sigma j) hinj_neg
    (fun j ↦ sd.gamma j * (net.complexGenerator (sd.phi j) x + sd.sigma j * sd.phi j x))
    hvanish ℓ
  have hsum0 := (mul_eq_zero.mp hcoeff).resolve_left (hγ ℓ)
  rw [neg_mul, eq_neg_iff_add_eq_zero]
  exact hsum0

/-- Spectral Identifiability specialized directly to any `IsReactionProcess` and bounded
real observable `f`. -/
theorem ComplexSDNet.identifiability_of_isReactionProcess {N M r : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (sd : ComplexSDNet N r)
    (f : (Fin N → ℕ) → ℝ) (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B)
    (hσ : Function.Injective sd.sigma) (hγ : ∀ ℓ : Fin r, sd.gamma ℓ ≠ 0)
    (hmatch : ∀ x t, 0 ≤ t → sd.eval x t = (expectedOutput P X x f t : ℂ)) :
    ∀ ℓ x, net.complexGenerator (sd.phi ℓ) x = (-sd.sigma ℓ) * sd.phi ℓ x := by
  refine sd.identifiability net (fun y τ ↦ (expectedOutput P X y f τ : ℂ)) hσ hγ hmatch
    (fun x t ht ↦ ?_)
  have hkbe := (hproc.hasDerivWithinAt_expectedOutput f hf x t ht).ofReal_comp
  rwa [← net.complexGenerator_ofReal] at hkbe

end SDNetArchitecture

section PoissonSDNetSection

/-- Real Poisson equation `𝔸F = U(f) - f` (`eq:poisson_eq`). -/
def IsPoissonSolution {N M : ℕ} (net : StochasticReactionNetwork N M) (uStat : ℝ)
    (f F : (Fin N → ℕ) → ℝ) : Prop :=
  ∀ x : Fin N → ℕ, net.generator F x = uStat - f x

theorem isPoissonSolution_def {N M : ℕ} (net : StochasticReactionNetwork N M) (uStat : ℝ)
    (f F : (Fin N → ℕ) → ℝ) :
    IsPoissonSolution net uStat f F = ∀ x, net.generator F x = uStat - f x := by rfl

@[simp]
theorem isPoissonSolution_iff {N M : ℕ} (net : StochasticReactionNetwork N M) (uStat : ℝ)
    (f F : (Fin N → ℕ) → ℝ) :
    IsPoissonSolution net uStat f F ↔ ∀ x, net.generator F x = uStat - f x := by rfl

/-- Complex Poisson equation `𝔸F = U(f) - f` for complex-valued functions `F`. -/
def IsComplexPoissonSolution {N M : ℕ} (net : StochasticReactionNetwork N M) (uStat : ℂ)
    (f F : (Fin N → ℕ) → ℂ) : Prop :=
  ∀ x : Fin N → ℕ, net.complexGenerator F x = uStat - f x

theorem isComplexPoissonSolution_def {N M : ℕ} (net : StochasticReactionNetwork N M) (uStat : ℂ)
    (f F : (Fin N → ℕ) → ℂ) :
    IsComplexPoissonSolution net uStat f F = ∀ x, net.complexGenerator F x = uStat - f x := by rfl

@[simp]
theorem isComplexPoissonSolution_iff {N M : ℕ} (net : StochasticReactionNetwork N M) (uStat : ℂ)
    (f F : (Fin N → ℕ) → ℂ) :
    IsComplexPoissonSolution net uStat f F ↔ ∀ x, net.complexGenerator F x = uStat - f x := by rfl

theorem isComplexPoissonSolution_ofReal {N M : ℕ} (net : StochasticReactionNetwork N M)
    (uStat : ℝ) (f F : (Fin N → ℕ) → ℝ) (h : IsPoissonSolution net uStat f F) :
    IsComplexPoissonSolution net (uStat : ℂ) (fun y ↦ (f y : ℂ)) (fun y ↦ (F y : ℂ)) := by
  intro x
  rw [StochasticReactionNetwork.complexGenerator_ofReal, h x]
  push_cast; rfl

/-- Poisson Spectral Decomposition-based network (`PoissonSDNet`, `eq:poisson_spectral_approx`). -/
structure PoissonSDNet (N r : ℕ) where
  /-- Decay-mode real parts `â_ℓ`. -/
  a : Fin r → ℝ
  /-- Decay-mode imaginary parts `b̂_ℓ`. -/
  b : Fin r → ℝ
  /-- Output coordinate real parts `ĝ_ℓ(f)`. -/
  g : Fin r → ℝ
  /-- Output coordinate imaginary parts `ĥ_ℓ(f)`. -/
  h : Fin r → ℝ
  /-- Eigenfunction real parts `ĉ_ℓ(x)`. -/
  phiRe : Fin r → (Fin N → ℕ) → ℝ
  /-- Eigenfunction imaginary parts `d̂_ℓ(x)`. -/
  phiIm : Fin r → (Fin N → ℕ) → ℝ

/-- Extract the P-SDnet from a trained `ComplexSDNet`. -/
def ComplexSDNet.toPoisson {N r : ℕ} (sd : ComplexSDNet N r) : PoissonSDNet N r where
  a := sd.a
  b := sd.b
  g := sd.g
  h := sd.h
  phiRe := sd.phiRe
  phiIm := sd.phiIm

/-- Instantiate a `PoissonSDNet` directly from a `FeedforwardMLP`. -/
def PoissonSDNet.ofMLP {N r : ℕ} (a b g h : Fin r → ℝ) (mlp : FeedforwardMLP N (2 * r)) :
    PoissonSDNet N r :=
  (ComplexSDNet.ofMLP 0 a b g h mlp).toPoisson

/-- Complex decay mode `σ̂_ℓ = â_ℓ + i b̂_ℓ` of `PoissonSDNet`. -/
def PoissonSDNet.sigma {N r : ℕ} (psd : PoissonSDNet N r) (ℓ : Fin r) : ℂ :=
  (psd.a ℓ : ℂ) + (psd.b ℓ : ℂ) * Complex.I

theorem PoissonSDNet.sigma_def {N r : ℕ} (psd : PoissonSDNet N r) (ℓ : Fin r) :
    psd.sigma ℓ = (psd.a ℓ : ℂ) + (psd.b ℓ : ℂ) * Complex.I := by rfl

@[simp]
theorem PoissonSDNet.sigma_re {N r : ℕ} (psd : PoissonSDNet N r) (ℓ : Fin r) :
    (psd.sigma ℓ).re = psd.a ℓ := by simp [PoissonSDNet.sigma]

@[simp]
theorem PoissonSDNet.sigma_im {N r : ℕ} (psd : PoissonSDNet N r) (ℓ : Fin r) :
    (psd.sigma ℓ).im = psd.b ℓ := by simp [PoissonSDNet.sigma]

/-- Complex coordinate `γ̂_ℓ(f) = ĝ_ℓ(f) + i ĥ_ℓ(f)` of `PoissonSDNet`. -/
def PoissonSDNet.gamma {N r : ℕ} (psd : PoissonSDNet N r) (ℓ : Fin r) : ℂ :=
  (psd.g ℓ : ℂ) + (psd.h ℓ : ℂ) * Complex.I

theorem PoissonSDNet.gamma_def {N r : ℕ} (psd : PoissonSDNet N r) (ℓ : Fin r) :
    psd.gamma ℓ = (psd.g ℓ : ℂ) + (psd.h ℓ : ℂ) * Complex.I := by rfl

/-- Complex eigenfunction surrogate `φ̂_ℓ(x) = ĉ_ℓ(x) + i d̂_ℓ(x)` of `PoissonSDNet`. -/
def PoissonSDNet.phi {N r : ℕ} (psd : PoissonSDNet N r) (ℓ : Fin r) (x : Fin N → ℕ) : ℂ :=
  (psd.phiRe ℓ x : ℂ) + (psd.phiIm ℓ x : ℂ) * Complex.I

theorem PoissonSDNet.phi_def {N r : ℕ} (psd : PoissonSDNet N r) (ℓ : Fin r) :
    psd.phi ℓ = fun x ↦ (psd.phiRe ℓ x : ℂ) + (psd.phiIm ℓ x : ℂ) * Complex.I := by rfl

@[simp]
theorem PoissonSDNet.phi_apply {N r : ℕ} (psd : PoissonSDNet N r) (ℓ : Fin r) (x : Fin N → ℕ) :
    psd.phi ℓ x = (psd.phiRe ℓ x : ℂ) + (psd.phiIm ℓ x : ℂ) * Complex.I := by rfl

@[simp]
theorem ComplexSDNet.toPoisson_sigma {N r : ℕ} (sd : ComplexSDNet N r) (ℓ : Fin r) :
    sd.toPoisson.sigma ℓ = sd.sigma ℓ := by rfl

@[simp]
theorem ComplexSDNet.toPoisson_gamma {N r : ℕ} (sd : ComplexSDNet N r) (ℓ : Fin r) :
    sd.toPoisson.gamma ℓ = sd.gamma ℓ := by rfl

@[simp]
theorem ComplexSDNet.toPoisson_phi {N r : ℕ} (sd : ComplexSDNet N r) (ℓ : Fin r) :
    sd.toPoisson.phi ℓ = sd.phi ℓ := by rfl

/-- Complex evaluation `F̂_η(x) = ∑_ℓ (γ̂_ℓ(f) / σ̂_ℓ) φ̂_ℓ(x)` (`eq:poisson_spectral_approx`). -/
noncomputable def PoissonSDNet.eval {N r : ℕ} (psd : PoissonSDNet N r)
    (x : Fin N → ℕ) : ℂ :=
  ∑ ℓ : Fin r, (psd.gamma ℓ / psd.sigma ℓ) * psd.phi ℓ x

theorem PoissonSDNet.eval_def {N r : ℕ} (psd : PoissonSDNet N r) (x : Fin N → ℕ) :
    psd.eval x = ∑ ℓ : Fin r, (psd.gamma ℓ / psd.sigma ℓ) * psd.phi ℓ x := by rfl

/-- Real part `Re(F̂_η(x))` of `PoissonSDNet.eval`. -/
noncomputable def PoissonSDNet.evalReal {N r : ℕ} (psd : PoissonSDNet N r)
    (x : Fin N → ℕ) : ℝ :=
  (psd.eval x).re

theorem PoissonSDNet.evalReal_def {N r : ℕ} (psd : PoissonSDNet N r) (x : Fin N → ℕ) :
    psd.evalReal x = (psd.eval x).re := by rfl

/-- Action of the Markov generator `𝔸` on P-SDnet (`eq:operator_on_poisson`):
`𝔸F̂_η(x) = ∑_k λ_k(x) ∑_ℓ (γ̂_ℓ(f) / σ̂_ℓ) Δ_{ζ_k} φ̂_ℓ(x)`. -/
theorem PoissonSDNet.complexGenerator_eval {N M r : ℕ} (net : StochasticReactionNetwork N M)
    (psd : PoissonSDNet N r) (x : Fin N → ℕ) :
    net.complexGenerator psd.eval x =
      ∑ k : Fin M, (net.propensity k x : ℂ) *
        ∑ ℓ : Fin r, (psd.gamma ℓ / psd.sigma ℓ) * shiftDiff (net.stoich k) (psd.phi ℓ) x := by
  rw [StochasticReactionNetwork.complexGenerator_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  simp only [shiftDiff_apply, PoissonSDNet.eval_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- Exact finite-mode complex Poisson verification: if each `psd.phi ℓ` is an eigenfunction of
`𝔸` with nonzero decay mode `psd.sigma ℓ ≠ 0`, and `f(x) = u + ∑_ℓ γ̂_ℓ φ̂_ℓ(x)`, then
`psd.eval` solves `𝔸F̂ = u - f`. -/
theorem PoissonSDNet.isComplexPoisson_of_eigenfunctions {N M r : ℕ}
    (net : StochasticReactionNetwork N M) (psd : PoissonSDNet N r) (u : ℂ)
    (f : (Fin N → ℕ) → ℂ)
    (hσ : ∀ ℓ : Fin r, psd.sigma ℓ ≠ 0)
    (heig : ∀ ℓ x, net.complexGenerator (psd.phi ℓ) x = (-psd.sigma ℓ) * psd.phi ℓ x)
    (hf : ∀ x, f x = u + ∑ ℓ : Fin r, psd.gamma ℓ * psd.phi ℓ x) :
    IsComplexPoissonSolution net u f psd.eval := by
  intro x
  rw [psd.complexGenerator_eval, hf x]
  have hswap : (∑ k : Fin M, (net.propensity k x : ℂ) *
      ∑ ℓ : Fin r, (psd.gamma ℓ / psd.sigma ℓ) * shiftDiff (net.stoich k) (psd.phi ℓ) x) =
      ∑ ℓ : Fin r, (psd.gamma ℓ / psd.sigma ℓ) * net.complexGenerator (psd.phi ℓ) x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [StochasticReactionNetwork.complexGenerator_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hswap]
  have hterm : ∀ ℓ ∈ (Finset.univ : Finset (Fin r)),
      (psd.gamma ℓ / psd.sigma ℓ) * net.complexGenerator (psd.phi ℓ) x =
        -(psd.gamma ℓ * psd.phi ℓ x) := fun ℓ _ ↦ by
    rw [heig ℓ x]
    have hs := hσ ℓ
    field_simp [hs]
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
  ring

/-- Real-valued exact Poisson verification for `psd.evalReal`. -/
theorem PoissonSDNet.isPoisson_evalReal_of_eigenfunctions {N M r : ℕ}
    (net : StochasticReactionNetwork N M) (psd : PoissonSDNet N r) (u : ℝ)
    (f : (Fin N → ℕ) → ℝ)
    (hσ : ∀ ℓ : Fin r, psd.sigma ℓ ≠ 0)
    (heig : ∀ ℓ x, net.complexGenerator (psd.phi ℓ) x = (-psd.sigma ℓ) * psd.phi ℓ x)
    (hf : ∀ x, f x = u + (∑ ℓ : Fin r, psd.gamma ℓ * psd.phi ℓ x).re) :
    IsPoissonSolution net u f psd.evalReal := by
  intro x
  have hc := psd.isComplexPoisson_of_eigenfunctions net (u : ℂ)
    (fun y ↦ (u : ℂ) + ∑ ℓ : Fin r, psd.gamma ℓ * psd.phi ℓ y) hσ heig (fun _ ↦ rfl) x
  have hre := congr_arg Complex.re hc
  rw [net.complexGenerator_re] at hre
  have hreal_eval : (fun z ↦ (psd.eval z).re) = psd.evalReal := rfl
  rw [hreal_eval] at hre
  rw [hre, hf x]
  simp

/-- Step 1 of Appendix A.1 (`eq:integrated_poisson_finite`): integrating the Poisson equation
`𝔸F = uStat - f` along trajectories over `[0, t]` and taking expectation. -/
theorem IsReactionProcess.poisson_integrated_finite {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {t : ℝ} (ht : 0 ≤ t)
    (uStat : ℝ) (f F : (Fin N → ℕ) → ℝ)
    (hP : IsPoissonSolution net uStat f F)
    (hF : ∃ B : ℝ, ∀ y, |F y| ≤ B) (hf : ∃ B' : ℝ, ∀ y, |f y| ≤ B') :
    (∫ ω, (∫ s in (0 : ℝ)..t, net.generator F (X s ω)) ∂(P x) =
        expectedOutput P X x F t - F x) ∧
      (∫ ω, (∫ s in (0 : ℝ)..t, net.generator F (X s ω)) ∂(P x) =
        ∫ s in (0 : ℝ)..t, (uStat - expectedOutput P X x f s)) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  have hd1 := hproc.dynkin_formula x le_rfl ht F hF
  have hd2 := hproc.dynkin_formula_integral x le_rfl ht F hF
  rw [hproc.expectedOutput_zero] at hd1 hd2
  refine ⟨hd1.symm, ?_⟩
  rw [← hd1, hd2]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hgen : net.generator F = fun y ↦ uStat - f y := funext hP
  obtain ⟨Bf, hBf⟩ := hf
  have hf_int : Integrable (fun ω ↦ f (X s ω)) (P x) :=
    Integrable.of_bound
      ((measurable_of_countable f).comp (hproc.measurable_state_at s)).aestronglyMeasurable
      Bf (Filter.Eventually.of_forall fun ω ↦ hBf _)
  rw [expectedOutput_apply, hgen]
  change (∫ ω, (uStat - f (X s ω)) ∂(P x)) = uStat - expectedOutput P X x f s
  rw [integral_sub (integrable_const uStat) hf_int, integral_const, probReal_univ, one_smul,
    expectedOutput_apply]

/-- Step 2 of Appendix A.1 (`eq:integrated_poisson_lhs`): under zero stationary mean `U(F) = 0`
(`Tendsto (expectedOutput P X x F) atTop (𝓝 0)`), the expected integrated generator converges to
`-F(x)` as `t → ∞`. -/
theorem IsReactionProcess.poisson_integrated_lhs_tendsto {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) (F : (Fin N → ℕ) → ℝ)
    (hF : ∃ B : ℝ, ∀ y, |F y| ≤ B)
    (hzero : Tendsto (fun t ↦ expectedOutput P X x F t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∫ ω, (∫ s in (0 : ℝ)..t, net.generator F (X s ω)) ∂(P x))
      atTop (𝓝 (-F x)) := by
  have hev : (fun t ↦ ∫ ω, (∫ s in (0 : ℝ)..t, net.generator F (X s ω)) ∂(P x)) =ᶠ[atTop]
      fun t ↦ expectedOutput P X x F t - F x := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h := hproc.dynkin_formula x le_rfl ht F hF
    rw [hproc.expectedOutput_zero] at h
    exact h.symm
  refine Tendsto.congr' hev.symm ?_
  simpa using hzero.sub_const (F x)

private lemma intervalIntegral_cexp_neg_mul {σ : ℂ} (hσ : σ ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Complex.exp (-σ * (s : ℂ)) =
      (1 - Complex.exp (-σ * (t : ℂ))) / σ := by
  let G : ℝ → ℂ := fun s ↦ -(Complex.exp (-σ * (s : ℂ)) / σ)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt G (Complex.exp (-σ * (s : ℂ))) s :=
    fun s _ ↦ by
      have hlin : HasDerivAt (fun τ : ℝ ↦ -σ * (τ : ℂ)) (-σ * 1) s :=
        ((hasDerivAt_id s).ofReal_comp).const_mul (-σ)
      refine (((hlin.cexp).div_const σ).neg).congr_deriv ?_
      field_simp [hσ]
  have hint : IntervalIntegrable (fun s ↦ Complex.exp (-σ * (s : ℂ))) volume 0 t :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [G]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  ring

/-- Step 3 of Appendix A.1 (finite-mode version, `eq:integrated_poisson_rhs`): integrating a
finite spectral expansion over `[0, t]` and taking `t → ∞`. -/
theorem poisson_integrated_rhs_tendsto_fin {N r : ℕ} (x : Fin N → ℕ)
    (σ γ : Fin r → ℂ) (φ : Fin r → (Fin N → ℕ) → ℂ)
    (hσ : ∀ ℓ : Fin r, 0 < (σ ℓ).re) :
    (∀ t : ℝ, (∫ s in (0 : ℝ)..t, -∑ ℓ : Fin r, spectralTerm (σ ℓ) (γ ℓ) (φ ℓ) x s) =
        -∑ ℓ : Fin r, (γ ℓ * φ ℓ x / σ ℓ) * (1 - Complex.exp (-σ ℓ * (t : ℂ)))) ∧
      Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, -∑ ℓ : Fin r, spectralTerm (σ ℓ) (γ ℓ) (φ ℓ) x s)
        atTop (𝓝 (-∑ ℓ : Fin r, γ ℓ * φ ℓ x / σ ℓ)) := by
  have hne : ∀ ℓ : Fin r, σ ℓ ≠ 0 := fun ℓ h0 ↦ by
    have hr := hσ ℓ; rw [h0] at hr; simp at hr
  have hid : ∀ t : ℝ,
      (∫ s in (0 : ℝ)..t, -∑ ℓ : Fin r, spectralTerm (σ ℓ) (γ ℓ) (φ ℓ) x s) =
        -∑ ℓ : Fin r, (γ ℓ * φ ℓ x / σ ℓ) * (1 - Complex.exp (-σ ℓ * (t : ℂ))) := fun t ↦ by
    have hint : ∀ ℓ ∈ (Finset.univ : Finset (Fin r)),
        IntervalIntegrable (fun s ↦ spectralTerm (σ ℓ) (γ ℓ) (φ ℓ) x s) volume 0 t :=
      fun ℓ _ ↦ Continuous.intervalIntegrable (by
        simp only [spectralTerm_apply]
        exact ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const).mul
          continuous_const) 0 t
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum hint]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hmul : (fun s : ℝ ↦ spectralTerm (σ ℓ) (γ ℓ) (φ ℓ) x s) =
        fun s : ℝ ↦ Complex.exp (-σ ℓ * (s : ℂ)) * (γ ℓ * φ ℓ x) :=
      funext fun s ↦ by simp [spectralTerm_apply, mul_assoc]
    rw [hmul, intervalIntegral.integral_mul_const, intervalIntegral_cexp_neg_mul (hne ℓ) t]
    ring
  refine ⟨hid, ?_⟩
  simp_rw [hid]
  refine Tendsto.neg (tendsto_finsetSum Finset.univ fun ℓ _ ↦ ?_)
  have h0 : Tendsto (fun t : ℝ ↦ (γ ℓ * φ ℓ x / σ ℓ) * (1 - Complex.exp (-σ ℓ * (t : ℂ))))
      atTop (𝓝 ((γ ℓ * φ ℓ x / σ ℓ) * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_cexp_neg_mul_zero (hσ ℓ)))
  simpa only [sub_zero, mul_one] using h0

/-- Step 3 of Appendix A.1 (`eq:integrated_poisson_rhs`): integrating the infinite spectral series
over `[0, t]` and taking `t → ∞` under `Summable (fun ℓ ↦ ‖γ ℓ * φ ℓ x‖ / (σ ℓ).re)`. -/
theorem poisson_integrated_rhs_tendsto {N : ℕ} (x : Fin N → ℕ)
    (σ γ : ℕ → ℂ) (φ : ℕ → (Fin N → ℕ) → ℂ)
    (hσ : ∀ ℓ : ℕ, 0 < (σ ℓ).re)
    (hsum : Summable fun ℓ : ℕ ↦ ‖γ ℓ * φ ℓ x‖ / (σ ℓ).re) :
    (∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, -∑' ℓ : ℕ, spectralTerm (σ ℓ) (γ ℓ) (φ ℓ) x s) =
        -∑' ℓ : ℕ, (γ ℓ * φ ℓ x / σ ℓ) * (1 - Complex.exp (-σ ℓ * (t : ℂ)))) ∧
      Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, -∑' ℓ : ℕ, spectralTerm (σ ℓ) (γ ℓ) (φ ℓ) x s)
        atTop (𝓝 (-∑' ℓ : ℕ, γ ℓ * φ ℓ x / σ ℓ)) := by
  have hne : ∀ ℓ : ℕ, σ ℓ ≠ 0 := fun ℓ h0 ↦ by
    have hr := hσ ℓ; rw [h0] at hr; simp at hr
  have hid : ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, -∑' ℓ : ℕ, spectralTerm (σ ℓ) (γ ℓ) (φ ℓ) x s) =
        -∑' ℓ : ℕ, (γ ℓ * φ ℓ x / σ ℓ) * (1 - Complex.exp (-σ ℓ * (t : ℂ))) := by
    intro t ht
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 t)
    have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
    let F : ℕ → ℝ → ℂ := fun ℓ s ↦ spectralTerm (σ ℓ) (γ ℓ) (φ ℓ) x s
    have hF_cont : ∀ ℓ : ℕ, Continuous (F ℓ) := fun ℓ ↦ by
      simp only [F, spectralTerm_apply]
      exact ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const).mul
        continuous_const
    have hF_int : ∀ ℓ : ℕ, Integrable (F ℓ) μ := fun ℓ ↦
      (hF_cont ℓ).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hF_norm_eq : ∀ ℓ : ℕ, ∫ s, ‖F ℓ s‖ ∂μ =
        ‖γ ℓ * φ ℓ x‖ * ((1 - Real.exp (-(σ ℓ).re * t)) / (σ ℓ).re) := fun ℓ ↦ by
      rw [← intervalIntegral.integral_of_le ht]
      have hpt : (fun s ↦ ‖F ℓ s‖) =
          fun s ↦ Real.exp (-(σ ℓ).re * s) * ‖γ ℓ * φ ℓ x‖ := funext fun s ↦ by
        simp only [F, spectralTerm_apply, norm_mul, Complex.norm_exp]
        have hre : (-σ ℓ * (s : ℂ)).re = -(σ ℓ).re * s := by simp
        rw [hre]; ring
      rw [hpt, intervalIntegral.integral_mul_const]
      let G : ℝ → ℝ := fun s ↦ -(Real.exp (-(σ ℓ).re * s) / (σ ℓ).re)
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt G (Real.exp (-(σ ℓ).re * s)) s :=
        fun s _ ↦ by
          have hlin : HasDerivAt (fun τ : ℝ ↦ -(σ ℓ).re * τ) (-(σ ℓ).re * 1) s :=
            (hasDerivAt_id s).const_mul (-(σ ℓ).re)
          refine (((hlin.exp).div_const (σ ℓ).re).neg).congr_deriv ?_
          field_simp [(hσ ℓ).ne']
      have hint : IntervalIntegrable (fun s ↦ Real.exp (-(σ ℓ).re * s)) volume 0 t :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      dsimp only [G]
      simp only [mul_zero, Real.exp_zero]; ring
    have hF_sum : Summable fun ℓ : ℕ ↦ ∫ s, ‖F ℓ s‖ ∂μ := by
      refine hsum.of_nonneg_of_le (fun ℓ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun ℓ ↦ ?_
      rw [hF_norm_eq ℓ]
      have hdiv_le : (1 - Real.exp (-(σ ℓ).re * t)) / (σ ℓ).re ≤ 1 / (σ ℓ).re :=
        div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(σ ℓ).re * t)]) (hσ ℓ).le
      calc ‖γ ℓ * φ ℓ x‖ * ((1 - Real.exp (-(σ ℓ).re * t)) / (σ ℓ).re)
          ≤ ‖γ ℓ * φ ℓ x‖ * (1 / (σ ℓ).re) :=
            mul_le_mul_of_nonneg_left hdiv_le (norm_nonneg _)
        _ = ‖γ ℓ * φ ℓ x‖ / (σ ℓ).re := by ring
    have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
    have hterm_eq : ∀ ℓ : ℕ, ∫ s, F ℓ s ∂μ =
        (γ ℓ * φ ℓ x / σ ℓ) * (1 - Complex.exp (-σ ℓ * (t : ℂ))) := fun ℓ ↦ by
      rw [← intervalIntegral.integral_of_le ht]
      have hpt : (fun s : ℝ ↦ F ℓ s) =
          fun s : ℝ ↦ Complex.exp (-σ ℓ * (s : ℂ)) * (γ ℓ * φ ℓ x) :=
        funext fun s ↦ by simp [F, spectralTerm_apply, mul_assoc]
      rw [hpt, intervalIntegral.integral_mul_const, intervalIntegral_cexp_neg_mul (hne ℓ) t]
      ring
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le ht]
    change -(∫ s, ∑' ℓ : ℕ, F ℓ s ∂μ) = _
    rw [← htsum]; simp_rw [hterm_eq]
  refine ⟨hid, ?_⟩
  have hev : (fun t ↦ ∫ s in (0 : ℝ)..t, -∑' ℓ : ℕ, spectralTerm (σ ℓ) (γ ℓ) (φ ℓ) x s) =ᶠ[atTop]
      fun t ↦ -∑' ℓ : ℕ, (γ ℓ * φ ℓ x / σ ℓ) * (1 - Complex.exp (-σ ℓ * (t : ℂ))) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hid t ht
  refine Tendsto.congr' hev.symm (Tendsto.neg ?_)
  refine tendsto_tsum_of_dominated_convergence (h_sum := hsum.mul_left 2) ?_ ?_
  · intro ℓ
    have h0 : Tendsto (fun t : ℝ ↦ (γ ℓ * φ ℓ x / σ ℓ) * (1 - Complex.exp (-σ ℓ * (t : ℂ))))
        atTop (𝓝 ((γ ℓ * φ ℓ x / σ ℓ) * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_cexp_neg_mul_zero (hσ ℓ)))
    simpa only [sub_zero, mul_one] using h0
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht ℓ
    have hexp_le : ‖Complex.exp (-σ ℓ * (t : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      have hre : (-σ ℓ * (t : ℂ)).re = -(σ ℓ).re * t := by simp
      rw [hre, Real.exp_le_one_iff]
      nlinarith [hσ ℓ, ht]
    have hsub_le : ‖1 - Complex.exp (-σ ℓ * (t : ℂ))‖ ≤ 2 := by
      calc ‖(1 : ℂ) - Complex.exp (-σ ℓ * (t : ℂ))‖
          ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-σ ℓ * (t : ℂ))‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by rw [norm_one]; linarith
        _ = 2 := by norm_num
    have hσ_le : (σ ℓ).re ≤ ‖σ ℓ‖ :=
      (le_abs_self (σ ℓ).re).trans (Complex.abs_re_le_norm (σ ℓ))
    rw [norm_mul, norm_div]
    calc (‖γ ℓ * φ ℓ x‖ / ‖σ ℓ‖) * ‖1 - Complex.exp (-σ ℓ * (t : ℂ))‖
        ≤ (‖γ ℓ * φ ℓ x‖ / (σ ℓ).re) * 2 :=
          mul_le_mul (div_le_div_of_nonneg_left (norm_nonneg _) (hσ ℓ) hσ_le) hsub_le
            (norm_nonneg _) (div_nonneg (norm_nonneg _) (hσ ℓ).le)
      _ = 2 * (‖γ ℓ * φ ℓ x‖ / (σ ℓ).re) := by ring

private lemma poisson_spectral_limit_aux {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ)
    (uStat : ℝ) (f F : (Fin N → ℕ) → ℝ)
    (hP : IsPoissonSolution net uStat f F)
    (hF : ∃ B : ℝ, ∀ y, |F y| ≤ B) (hf : ∃ B' : ℝ, ∀ y, |f y| ≤ B')
    (hzero : Tendsto (fun t ↦ expectedOutput P X x F t) atTop (𝓝 0))
    (rhs : ℝ → ℂ) (lim : ℂ)
    (hspec : ∀ s : ℝ, 0 ≤ s → (uStat : ℂ) - (expectedOutput P X x f s : ℂ) = rhs s)
    (hrhs : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, rhs s) atTop (𝓝 (-lim))) :
    (F x : ℂ) = lim := by
  have hlhs_c : Tendsto (fun t ↦
      ((∫ ω, (∫ s in (0 : ℝ)..t, net.generator F (X s ω)) ∂(P x) : ℝ) : ℂ))
      atTop (𝓝 ((-F x : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto).comp
      (hproc.poisson_integrated_lhs_tendsto x F hF hzero)
  have heq : ∀ t : ℝ, 0 ≤ t →
      ((∫ ω, (∫ s in (0 : ℝ)..t, net.generator F (X s ω)) ∂(P x) : ℝ) : ℂ) =
        ∫ s in (0 : ℝ)..t, rhs s := fun t ht ↦ by
    rw [(hproc.poisson_integrated_finite x ht uStat f F hP hF hf).2,
      ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs
    simpa [Complex.ofReal_sub] using hspec s hs.1
  have hrhs_c : Tendsto (fun t ↦
      ((∫ ω, (∫ s in (0 : ℝ)..t, net.generator F (X s ω)) ∂(P x) : ℝ) : ℂ))
      atTop (𝓝 (-lim)) :=
    hrhs.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (heq t ht).symm)
  have huniq := tendsto_nhds_unique hlhs_c hrhs_c
  simpa [Complex.ofReal_neg, neg_inj] using huniq

/-- Step 4 of Appendix A.1 (`eq:poisson_spectral`): equating the large-time limits from Steps 2
and 3 yields the spectral series `F(x) = ∑'_ℓ (γ_ℓ(f) / σ_ℓ) φ_ℓ(x)`. -/
theorem IsReactionProcess.poisson_spectral_limit {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ)
    (uStat : ℝ) (f F : (Fin N → ℕ) → ℝ)
    (σ γ : ℕ → ℂ) (φ : ℕ → (Fin N → ℕ) → ℂ)
    (hP : IsPoissonSolution net uStat f F)
    (hF : ∃ B : ℝ, ∀ y, |F y| ≤ B) (hf : ∃ B' : ℝ, ∀ y, |f y| ≤ B')
    (hzero : Tendsto (fun t ↦ expectedOutput P X x F t) atTop (𝓝 0))
    (hspec : ∀ s : ℝ, 0 ≤ s →
      (uStat : ℂ) - (expectedOutput P X x f s : ℂ) =
        -∑' ℓ : ℕ, spectralTerm (σ ℓ) (γ ℓ) (φ ℓ) x s)
    (hσ : ∀ ℓ : ℕ, 0 < (σ ℓ).re)
    (hsum : Summable fun ℓ : ℕ ↦ ‖γ ℓ * φ ℓ x‖ / (σ ℓ).re) :
    (F x : ℂ) = ∑' ℓ : ℕ, (γ ℓ / σ ℓ) * φ ℓ x := by
  have h := poisson_spectral_limit_aux hproc x uStat f F hP hF hf hzero
    (fun s ↦ -∑' ℓ : ℕ, spectralTerm (σ ℓ) (γ ℓ) (φ ℓ) x s) (∑' ℓ : ℕ, γ ℓ * φ ℓ x / σ ℓ)
    hspec (poisson_integrated_rhs_tendsto x σ γ φ hσ hsum).2
  exact h.trans (tsum_congr fun ℓ ↦ by ring)

/-- Finite-mode version of Step 4 (`eq:poisson_spectral`). -/
theorem IsReactionProcess.poisson_spectral_limit_fin {N M r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ)
    (uStat : ℝ) (f F : (Fin N → ℕ) → ℝ)
    (σ γ : Fin r → ℂ) (φ : Fin r → (Fin N → ℕ) → ℂ)
    (hP : IsPoissonSolution net uStat f F)
    (hF : ∃ B : ℝ, ∀ y, |F y| ≤ B) (hf : ∃ B' : ℝ, ∀ y, |f y| ≤ B')
    (hzero : Tendsto (fun t ↦ expectedOutput P X x F t) atTop (𝓝 0))
    (hspec : ∀ s : ℝ, 0 ≤ s →
      (uStat : ℂ) - (expectedOutput P X x f s : ℂ) =
        -∑ ℓ : Fin r, spectralTerm (σ ℓ) (γ ℓ) (φ ℓ) x s)
    (hσ : ∀ ℓ : Fin r, 0 < (σ ℓ).re) :
    (F x : ℂ) = ∑ ℓ : Fin r, (γ ℓ / σ ℓ) * φ ℓ x := by
  have h := poisson_spectral_limit_aux hproc x uStat f F hP hF hf hzero
    (fun s ↦ -∑ ℓ : Fin r, spectralTerm (σ ℓ) (γ ℓ) (φ ℓ) x s) (∑ ℓ : Fin r, γ ℓ * φ ℓ x / σ ℓ)
    hspec (poisson_integrated_rhs_tendsto_fin x σ γ φ hσ).2
  exact h.trans (Finset.sum_congr rfl fun ℓ _ ↦ by ring)

end PoissonSDNetSection

section RunningExampleChecks

/-- First eigenfunction `φ₁(x) = x_0` of the pure degradation network `S → ∅` with eigenvalue
`-θ` (`eq:pure_death_spectral_components`). -/
theorem pureDegradation_eigenfunction_one {θ : ℝ} (hθ : 0 ≤ θ) (x : Fin 1 → ℕ) :
    (pureDegradationNetwork θ hθ).complexGenerator (fun y ↦ (y 0 : ℂ)) x =
      (-(θ : ℂ)) * (x 0 : ℂ) := by
  rw [StochasticReactionNetwork.complexGenerator_apply, Fin.sum_univ_one,
    pureDegradationNetwork_propensity, shiftDiff_apply,
    ← StochasticReactionNetwork.jumpTarget_apply, pureDegradationNetwork_jumpTarget_apply]
  rcases Nat.eq_zero_or_pos (x 0) with hx0 | hxpos
  · simp [hx0]
  · have hsub : ((x 0 - 1 : ℕ) : ℂ) - (x 0 : ℂ) = -1 := by
      rw [Nat.cast_sub hxpos]; push_cast; ring
    rw [hsub]; push_cast; ring

/-- Second eigenfunction `φ₂(x) = x_0 (x_0 - 1)` of the pure degradation network `S → ∅` with
eigenvalue `-2θ` (`eq:pure_death_spectral_components`). -/
theorem pureDegradation_eigenfunction_two {θ : ℝ} (hθ : 0 ≤ θ) (x : Fin 1 → ℕ) :
    (pureDegradationNetwork θ hθ).complexGenerator
        (fun y ↦ (y 0 : ℂ) * ((y 0 : ℂ) - 1)) x =
      (-((2 * θ : ℝ) : ℂ)) * ((x 0 : ℂ) * ((x 0 : ℂ) - 1)) := by
  rw [StochasticReactionNetwork.complexGenerator_apply, Fin.sum_univ_one,
    pureDegradationNetwork_propensity, shiftDiff_apply,
    ← StochasticReactionNetwork.jumpTarget_apply, pureDegradationNetwork_jumpTarget_apply]
  rcases Nat.eq_zero_or_pos (x 0) with hx0 | hxpos
  · simp [hx0]
  · have hsub : ((x 0 - 1 : ℕ) : ℂ) = (x 0 : ℂ) - 1 := by
      rw [Nat.cast_sub hxpos]; push_cast; ring
    rw [hsub]; push_cast; ring

/-- First Koopman eigenfunction evolution `𝔼_x[c₁(X(t))] = e^{-θ t} c₁(x)` for `c₁(y) = y_0`
(`eq:1166`). -/
theorem pureDegradation_koopman_one {θ : ℝ} (hθ : 0 < θ) (x : Fin 1 → ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    expectedOutput (pureDegradationMeasure θ) pureDegradationState x (fun y ↦ (y 0 : ℝ)) t =
      Real.exp (-(θ * t)) * (x 0 : ℝ) := by
  rw [pureDegradation_first_moment hθ x ht, mul_comm]

/-- Second Koopman eigenfunction evolution `𝔼_x[c₂(X(t))] = e^{-2 θ t} c₂(x)` for
`c₂(y) = y_0 (y_0 - 1)` (`eq:1166`). -/
theorem pureDegradation_koopman_two {θ : ℝ} (hθ : 0 < θ) (x : Fin 1 → ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    expectedOutput (pureDegradationMeasure θ) pureDegradationState x
        (fun y ↦ (y 0 : ℝ) * ((y 0 : ℝ) - 1)) t =
      Real.exp (-(2 * θ * t)) * ((x 0 : ℝ) * ((x 0 : ℝ) - 1)) := by
  have hproc := isReactionProcess_pureDegradation hθ
  have : IsProbabilityMeasure (pureDegradationMeasure θ x) := hproc.isProbabilityMeasure x
  have hm_one : Integrable (fun ω : PureDeathSample ↦ (pureDegradationState t ω 0 : ℝ))
      (pureDegradationMeasure θ x) := by
    refine Integrable.of_bound
      (Measurable.of_discrete.comp ((measurable_pi_apply 0).comp
        (hproc.measurable_state_at t))).aestronglyMeasurable (x 0 : ℝ) ?_
    filter_upwards [ae_isGoodDeathSample hθ x] with ω hω
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), pureDegradationState_apply,
      ((isGoodDeathSample_iff x ω).mp hω).1]
    exact_mod_cast Nat.sub_le (x 0) _
  have hm_sq : Integrable (fun ω : PureDeathSample ↦ (pureDegradationState t ω 0 : ℝ) ^ 2)
      (pureDegradationMeasure θ x) := by
    refine Integrable.of_bound
      ((Measurable.of_discrete.comp ((measurable_pi_apply 0).comp
        (hproc.measurable_state_at t))).pow_const 2).aestronglyMeasurable ((x 0 : ℝ) ^ 2) ?_
    filter_upwards [ae_isGoodDeathSample hθ x] with ω hω
    have hle : (pureDegradationState t ω 0 : ℝ) ≤ x 0 := by
      rw [pureDegradationState_apply, ((isGoodDeathSample_iff x ω).mp hω).1]
      exact_mod_cast Nat.sub_le (x 0) _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (pureDegradationState t ω 0)]) hle
  have hsub : expectedOutput (pureDegradationMeasure θ) pureDegradationState x
      (fun y ↦ (y 0 : ℝ) * ((y 0 : ℝ) - 1)) t =
      expectedOutput (pureDegradationMeasure θ) pureDegradationState x (fun y ↦ (y 0 : ℝ) ^ 2) t -
        expectedOutput (pureDegradationMeasure θ) pureDegradationState x
          (fun y ↦ (y 0 : ℝ)) t := by
    have hfn : (fun ω : PureDeathSample ↦ (pureDegradationState t ω 0 : ℝ) *
        ((pureDegradationState t ω 0 : ℝ) - 1)) =
        fun ω ↦ (pureDegradationState t ω 0 : ℝ) ^ 2 - (pureDegradationState t ω 0 : ℝ) :=
      funext fun ω ↦ by ring
    rw [expectedOutput_apply, expectedOutput_apply, expectedOutput_apply, hfn,
      integral_sub hm_sq hm_one]
  rw [hsub, pureDegradation_second_moment hθ x ht, pureDegradation_first_moment hθ x ht]
  ring

/-- Exact 2-mode `ComplexSDNet` representing the second moment `f(x) = x_0²` of the pure
degradation network (`eq:pure_death_spectral_components`). -/
def pureDegradationSecondMomentSDNet (θ : ℝ) : ComplexSDNet 1 2 where
  uStat := 0
  a := ![θ, 2 * θ]
  b := ![0, 0]
  g := ![1, 1]
  h := ![0, 0]
  phiRe := ![fun y ↦ (y 0 : ℝ), fun y ↦ (y 0 : ℝ) * ((y 0 : ℝ) - 1)]
  phiIm := ![fun _ ↦ 0, fun _ ↦ 0]

/-- Spectral, matched-real, and output-consistency verification for
`pureDegradationSecondMomentSDNet` (`eq:1042`, `eq:1062`, `eq:1161`). -/
theorem pureDegradation_secondMoment_sdnet {θ : ℝ} (hθ : 0 < θ) (x : Fin 1 → ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    (pureDegradationSecondMomentSDNet θ).eval x t =
        (expectedOutput (pureDegradationMeasure θ) pureDegradationState x
          (fun y ↦ (y 0 : ℝ) ^ 2) t : ℂ) ∧
      (pureDegradationSecondMomentSDNet θ).toMatched.eval x t =
        expectedOutput (pureDegradationMeasure θ) pureDegradationState x
          (fun y ↦ (y 0 : ℝ) ^ 2) t ∧
      (x 0 : ℂ) ^ 2 = ((pureDegradationSecondMomentSDNet θ).uStat : ℂ) +
        ∑ ℓ : Fin 2, (pureDegradationSecondMomentSDNet θ).gamma ℓ *
          (pureDegradationSecondMomentSDNet θ).phi ℓ x := by
  have heval_re : (pureDegradationSecondMomentSDNet θ).evalReal x t =
      expectedOutput (pureDegradationMeasure θ) pureDegradationState x
        (fun y ↦ (y 0 : ℝ) ^ 2) t := by
    rw [ComplexSDNet.evalReal_eq, pureDegradation_second_moment hθ x ht]
    dsimp only [pureDegradationSecondMomentSDNet]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
      Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, sub_zero, zero_add]
    have hexp1 : Real.exp (-θ * t) = Real.exp (-(θ * t)) := by rw [neg_mul]
    have hexp2 : Real.exp (-(2 * θ) * t) = Real.exp (-(2 * θ * t)) := by congr 1; ring
    rw [hexp1, hexp2]; ring
  have him_exp : ∀ r : ℝ, (Complex.exp (-(r : ℂ) * (t : ℂ))).im = 0 := fun r ↦ by
    have harg : -(r : ℂ) * (t : ℂ) = (((-r * t : ℝ) : ℂ)) := by push_cast; ring
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_im]
  have heval_c : (pureDegradationSecondMomentSDNet θ).eval x t =
      (expectedOutput (pureDegradationMeasure θ) pureDegradationState x
        (fun y ↦ (y 0 : ℝ) ^ 2) t : ℂ) := by
    apply Complex.ext
    · simpa [ComplexSDNet.evalReal_def] using heval_re
    · rw [ComplexSDNet.eval_def, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_sum,
        Fin.sum_univ_two]
      dsimp only [pureDegradationSecondMomentSDNet]
      simp only [ComplexSDNet.sigma_def, ComplexSDNet.gamma_def, ComplexSDNet.phi_def,
        spectralTerm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero,
        zero_mul, add_zero, Complex.ofReal_one, mul_one, Complex.mul_im, Complex.ofReal_im,
        him_exp θ, him_exp (2 * θ), zero_mul, mul_zero]
  refine ⟨heval_c, ?_, ?_⟩
  · rw [ComplexSDNet.toMatched_eval, heval_re]
  · dsimp only [pureDegradationSecondMomentSDNet]
    simp only [ComplexSDNet.gamma_def, ComplexSDNet.phi_def, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.ofReal_one, one_mul]
    push_cast; ring

/-- Running-example Poisson equation verification (`eq:1218`): for `f(x) = x_0²`, the exact
2-mode `PoissonSDNet` satisfies `𝔸F(x) = -x_0²` when `θ > 0`. -/
theorem pureDegradation_poisson_secondMoment {θ : ℝ} (hθ : 0 < θ) (x : Fin 1 → ℕ) :
    (pureDegradationNetwork θ hθ.le).complexGenerator
        (pureDegradationSecondMomentSDNet θ).toPoisson.eval x = -((x 0 : ℂ) ^ 2) ∧
      (pureDegradationNetwork θ hθ.le).generator
        (pureDegradationSecondMomentSDNet θ).toPoisson.evalReal x = -((x 0 : ℝ) ^ 2) := by
  let psd := (pureDegradationSecondMomentSDNet θ).toPoisson
  have hσ : ∀ ℓ : Fin 2, psd.sigma ℓ ≠ 0 := Fin.forall_fin_two.mpr ⟨by
    simp [psd, ComplexSDNet.toPoisson, PoissonSDNet.sigma, pureDegradationSecondMomentSDNet,
      hθ.ne'], by
    simp [psd, ComplexSDNet.toPoisson, PoissonSDNet.sigma, pureDegradationSecondMomentSDNet,
      hθ.ne']⟩
  have heig0 : ∀ y, (pureDegradationNetwork θ hθ.le).complexGenerator (psd.phi 0) y =
      (-psd.sigma 0) * psd.phi 0 y := fun y ↦ by
    have h1 : psd.phi 0 = fun z ↦ (z 0 : ℂ) := funext fun z ↦ by
      simp [psd, ComplexSDNet.toPoisson, PoissonSDNet.phi, pureDegradationSecondMomentSDNet]
    have hs : psd.sigma 0 = (θ : ℂ) := by
      simp [psd, ComplexSDNet.toPoisson, PoissonSDNet.sigma, pureDegradationSecondMomentSDNet]
    rw [h1, hs]; exact pureDegradation_eigenfunction_one hθ.le y
  have heig1 : ∀ y, (pureDegradationNetwork θ hθ.le).complexGenerator (psd.phi 1) y =
      (-psd.sigma 1) * psd.phi 1 y := fun y ↦ by
    have h2 : psd.phi 1 = fun z ↦ (z 0 : ℂ) * ((z 0 : ℂ) - 1) := funext fun z ↦ by
      simp [psd, ComplexSDNet.toPoisson, PoissonSDNet.phi, pureDegradationSecondMomentSDNet]
    have hs : psd.sigma 1 = ((2 * θ : ℝ) : ℂ) := by
      simp [psd, ComplexSDNet.toPoisson, PoissonSDNet.sigma, pureDegradationSecondMomentSDNet]
    rw [h2, hs]; exact pureDegradation_eigenfunction_two hθ.le y
  have heig : ∀ ℓ y, (pureDegradationNetwork θ hθ.le).complexGenerator (psd.phi ℓ) y =
      (-psd.sigma ℓ) * psd.phi ℓ y := Fin.forall_fin_two.mpr ⟨heig0, heig1⟩
  have hc := psd.isComplexPoisson_of_eigenfunctions (pureDegradationNetwork θ hθ.le) 0
    (fun y ↦ (y 0 : ℂ) ^ 2) hσ heig (fun y ↦ by
      simp [psd, ComplexSDNet.toPoisson, PoissonSDNet.gamma, PoissonSDNet.phi,
        pureDegradationSecondMomentSDNet, Fin.sum_univ_two]
      ring) x
  have hr := psd.isPoisson_evalReal_of_eigenfunctions (pureDegradationNetwork θ hθ.le) 0
    (fun y ↦ (y 0 : ℝ) ^ 2) hσ heig (fun y ↦ by
      simp [psd, ComplexSDNet.toPoisson, PoissonSDNet.gamma, PoissonSDNet.phi,
        pureDegradationSecondMomentSDNet, Fin.sum_univ_two]
      ring) x
  rw [zero_sub] at hc hr
  exact ⟨hc, hr⟩

end RunningExampleChecks

end Papers.arxiv_2512_06294
