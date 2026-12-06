/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Habring, Alexander Falk, Thomas
   Pock, "Diffusion at Absolute Zero: Langevin Sampling Using Successive Moreau Envelopes
   [conference paper]", arXiv:2502.01358, https://arxiv.org/abs/2502.01358. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import PaperLib.Optimization.VariationalAnalysis.NonconvexMoreau
public import PaperLib.Probability.Diffusion.EulerMaruyamaLangevin
public import PaperLib.Probability.MarkovChain.InhomogeneousChain
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Definitions, Algorithm, and Standing Assumptions for Diffusion at Absolute Zero

This module formalizes the core mathematical definitions, the Diffusion at Absolute Zero (DAZ)
annealed Langevin Markov chain, the tempered soft-minimum diffusion potential, and the standing
regularity assumptions of Habring, Falk, and Pock (`arXiv:2502.01358`, Section II).

## Main declarations

* `Papers.arxiv_2502_01358.moreauPotential`, `Papers.arxiv_2502_01358.proxSet`,
  `Papers.arxiv_2502_01358.proxPoint`: the Moreau–Yosida envelope $M_G^t(x)$, proximal resolvent
  set $\mathrm{prox}_{t G}(x)$, and proximal selection on $\mathbb{R}^d$.
* `Papers.arxiv_2502_01358.perturbedPotential`, `Papers.arxiv_2502_01358.perturbedPartition`,
  `Papers.arxiv_2502_01358.perturbedGibbs`: the Moreau-smoothed potential $U^t = F + M_G^t$,
  normalizing constant $Z_t = \int_{\mathbb{R}^d} e^{-U^t(x)}\,dx$, and Gibbs probability measure
  $\pi^t \propto e^{-U^t}$ with respect to Lebesgue measure.
* `Papers.arxiv_2502_01358.dazDrift`, `Papers.arxiv_2502_01358.dazStep`,
  `Papers.arxiv_2502_01358.dazInnerChain`, `Papers.arxiv_2502_01358.dazAnnealedChain`,
  `Papers.arxiv_2502_01358.stdGaussian`, `Papers.arxiv_2502_01358.dazStepKernel`,
  `Papers.arxiv_2502_01358.dazScheduleKernel`, `Papers.arxiv_2502_01358.dazMarkovLaw`,
  `Papers.arxiv_2502_01358.dazProcess`, `Papers.arxiv_2502_01358.hasLaw_dazProcess`:
  the drift, single ULA transition, inner and backward-annealed ($n = N, \dots, 1$) recursions,
  and the Gaussian-driven time-inhomogeneous Markov chain and path law of Diffusion at Absolute
  Zero.
* `Papers.arxiv_2502_01358.diffusionPotential`: the tempered soft-minimum potential $G_T^t(x)$
  connecting DAZ to denoising score matching.
* `Papers.arxiv_2502_01358.eSubgradGrowth`, `Papers.arxiv_2502_01358.subgradGrowth`, and
  `Papers.arxiv_2502_01358.DazAssumptions`: the regular subgradient growth function $\phi(s)$ and
  standing assumptions.

## Source correspondence

Read against `main.tex` (`arXiv:2502.01358`):

* Eq. (1) (lines 59–61), Section II / Eq. (4) (lines 89–98):
  `moreauPotential`, `proxSet`, `proxPoint`, `perturbedPotential`, `perturbedPartition`,
  `perturbedGibbs`.
* Algorithm 1 (lines 99–115): `dazDrift`, `dazStep`, `dazInnerChain`, `dazAnnealedChain`,
  `stdGaussian`, `dazStepKernel`, `dazScheduleKernel`, `dazMarkovLaw`, `dazProcess`,
  `hasLaw_dazProcess`.
* Assumption 1 (lines 125–134): `eSubgradGrowth`, `subgradGrowth`, `DazAssumptions`.
* Section II-B / Eq. (8) (lines 254–256): `diffusionPotential`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2502_01358

section PotentialsAndGibbs

variable {d : ℕ}

/-- The Moreau–Yosida envelope $M_G^t(x) = \inf_{y \in \mathbb{R}^d} (G(y) + \|x - y\|^2 / (2 t))$
of $G : \mathbb{R}^d \to \mathbb{R}$ for $t \ge 0$ (specialized to `TauCeti.moreauEnvelope`). -/
@[nolint defsWithUnderscore]
def moreauPotential (G : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.moreauEnvelope (fun y ↦ (G y : EReal)) (Real.toNNReal t) x

/-- Defining formula for `moreauPotential`. -/
theorem moreauPotential_def (G : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    moreauPotential G t x =
      TauCeti.moreauEnvelope (fun y ↦ (G y : EReal)) (Real.toNNReal t) x := by
  unfold moreauPotential
  rfl

/-- The proximal resolvent set $\mathrm{prox}_{t G}(x)$ of global minimizers of
$y \mapsto G(y) + \frac{1}{2t}\|x - y\|^2$ on $\mathbb{R}^d$. -/
@[nolint defsWithUnderscore]
def proxSet (G : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.moreauYosidaResolvent (fun y ↦ (G y : EReal)) (Real.toNNReal t) x

/-- Defining formula for `proxSet`. -/
theorem proxSet_def (G : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    proxSet G t x =
      TauCeti.moreauYosidaResolvent (fun y ↦ (G y : EReal)) (Real.toNNReal t) x := by
  unfold proxSet
  rfl

/-- The proximal selection $\mathrm{prox}_{t G}(x) \in \mathbb{R}^d$, returning the unique
minimizer whenever `proxSet G t x` is a singleton and `x` otherwise. -/
@[nolint defsWithUnderscore]
def proxPoint (G : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  TauCeti.proximalMap (fun y ↦ (G y : EReal)) (Real.toNNReal t) x

/-- Defining formula for `proxPoint`. -/
theorem proxPoint_def (G : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    proxPoint G t x =
      TauCeti.proximalMap (fun y ↦ (G y : EReal)) (Real.toNNReal t) x := by
  unfold proxPoint
  rfl

/-- For $t > 0$ and bounded-below $G$, `moreauPotential G t x` equals the real infimum
$\inf_{y \in \mathbb{R}^d} (G(y) + \|x - y\|^2 / (2 t))$. -/
theorem moreauPotential_eq_sInf {G : EuclideanSpace ℝ (Fin d) → ℝ} (hbdd : BddBelow (Set.range G))
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    moreauPotential G t x =
      sInf (Set.range fun y : EuclideanSpace ℝ (Fin d) ↦ G y + ‖x - y‖ ^ 2 / (2 * t)) := by
  rw [moreauPotential_def,
    Optimization.moreauEnvelope_coe_eq_sInf hbdd (Real.toNNReal_pos.2 ht) x,
    Real.coe_toNNReal _ ht.le]

/-- Upper bound $M_G^t(x) \le G(y) + \|x - y\|^2 / (2 t)$ for $t > 0$ and bounded-below $G$. -/
theorem moreauPotential_le_add_div {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : BddBelow (Set.range G)) {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    moreauPotential G t x ≤ G y + ‖x - y‖ ^ 2 / (2 * t) := by
  rw [moreauPotential_def]
  have h := Optimization.moreauEnvelope_coe_le_add_div hbdd (Real.toNNReal_pos.2 ht) x y
  rwa [Real.coe_toNNReal _ ht.le] at h

/-- Lower bound $m \le M_G^t(x)$ when $m \le G(y)$ for all $y$ and $t > 0$. -/
theorem le_moreauPotential_of_forall_le {G : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℝ}
    (hm : ∀ y : EuclideanSpace ℝ (Fin d), m ≤ G y) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    m ≤ moreauPotential G t x := by
  rw [moreauPotential_def]
  exact Optimization.le_moreauEnvelope_coe_of_forall_le hm (Real.toNNReal_pos.2 ht) x

/-- Monotonicity of $t \mapsto M_G^t(x)$ on $(0, \infty)$: for $0 < s \le t$ and bounded-below $G$,
$M_G^t(x) \le M_G^s(x)$. -/
theorem moreauPotential_antitone {G : EuclideanSpace ℝ (Fin d) → ℝ} (hbdd : BddBelow (Set.range G))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    moreauPotential G t x ≤ moreauPotential G s x := by
  have ht : 0 < t := hs.trans_le hst
  rw [moreauPotential_eq_sInf hbdd ht x, moreauPotential_eq_sInf hbdd hs x]
  obtain ⟨m, hm⟩ := hbdd
  have hb_t :
      BddBelow (Set.range fun y : EuclideanSpace ℝ (Fin d) ↦ G y + ‖x - y‖ ^ 2 / (2 * t)) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hmy : m ≤ G y := hm ⟨y, rfl⟩
    have hpen : 0 ≤ ‖x - y‖ ^ 2 / (2 * t) := by positivity
    linarith
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  refine (csInf_le hb_t ⟨y, rfl⟩).trans ?_
  have hdiv : ‖x - y‖ ^ 2 / (2 * t) ≤ ‖x - y‖ ^ 2 / (2 * s) := by
    gcongr
  linarith

/-- At $t = 0$, $M_G^0(x) = G(x)$ for any real-valued function $G : \mathbb{R}^d \to \mathbb{R}$. -/
@[simp, grind =]
theorem moreauPotential_zero (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    moreauPotential G 0 x = G x := by
  rw [moreauPotential_def, Real.toNNReal_zero, TauCeti.moreauEnvelope_def]
  have hle : TauCeti.moreauYosida (fun y ↦ (G y : EReal)) 0 x ≤ (G x : EReal) :=
    TauCeti.moreauYosida_le_self _ 0 x
  have hge : (G x : EReal) ≤ TauCeti.moreauYosida (fun y ↦ (G y : EReal)) 0 x := by
    rw [TauCeti.moreauYosida_eq_iInf]
    refine le_iInf fun y ↦ ?_
    by_cases hy : y = x
    · subst hy; simp
    · have hed : edist x y ≠ 0 := by simpa [eq_comm] using hy
      rw [ENNReal.coe_zero, mul_zero, ENNReal.div_zero (pow_ne_zero 2 hed),
        EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  rw [le_antisymm hle hge, EReal.toReal_coe]

/-- For every $t \ge 0$ and bounded-below $G$, $M_G^t(x) \le G(x)$. -/
theorem moreauPotential_le_self {G : EuclideanSpace ℝ (Fin d) → ℝ} (hbdd : BddBelow (Set.range G))
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    moreauPotential G t x ≤ G x := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · simpa using moreauPotential_le_add_div hbdd hpos x x

/-- The Moreau-perturbed potential $U^t(x) = F(x) + M_G^t(x)$ for $t \ge 0$. -/
@[nolint defsWithUnderscore]
def perturbedPotential (F G : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  F x + moreauPotential G t x

/-- Defining formula for `perturbedPotential`. -/
theorem perturbedPotential_def (F G : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    perturbedPotential F G t x = F x + moreauPotential G t x := by
  unfold perturbedPotential
  rfl

/-- At $t = 0$, the perturbed potential reduces to the target potential $U^0(x) = F(x) + G(x)$. -/
@[simp, grind =]
theorem perturbedPotential_zero (F G : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    perturbedPotential F G 0 x = F x + G x := by
  simp [perturbedPotential_def]

/-- The normalizing partition function $Z_t = \int_{\mathbb{R}^d} e^{-U^t(x)}\,dx$ with respect to
Lebesgue measure on $\mathbb{R}^d$. -/
@[nolint defsWithUnderscore]
def perturbedPartition (F G : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) : ℝ :=
  MeasureTheory.gibbsPartition MeasureTheory.volume 1 (perturbedPotential F G t)

/-- Defining formula for `perturbedPartition`. -/
theorem perturbedPartition_def (F G : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    perturbedPartition F G t =
      ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-perturbedPotential F G t x) := by
  unfold perturbedPartition
  simp [MeasureTheory.gibbsPartition_def]

/-- The Moreau-perturbed Gibbs distribution $\pi^t(dx) = \frac{1}{Z_t} e^{-U^t(x)}\,dx$ on
$\mathbb{R}^d$. -/
@[nolint defsWithUnderscore]
def perturbedGibbs (F G : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  MeasureTheory.gibbsMeasure MeasureTheory.volume 1 (perturbedPotential F G t)

/-- Defining formula for `perturbedGibbs`. -/
theorem perturbedGibbs_def (F G : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    perturbedGibbs F G t =
      MeasureTheory.gibbsMeasure MeasureTheory.volume 1 (perturbedPotential F G t) := by
  unfold perturbedGibbs
  rfl

/-- The tempered soft-minimum diffusion potential
$G_T^t(x) = -T \log \int_{\mathbb{R}^d} \exp\bigl((-G(y) - \frac{1}{2t}\|x - y\|^2)/T\bigr)\,dy$
from Section II-B. -/
@[nolint defsWithUnderscore]
def diffusionPotential (G : EuclideanSpace ℝ (Fin d) → ℝ) (t T : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -T * Real.log (∫ y : EuclideanSpace ℝ (Fin d),
    Real.exp ((-G y - ‖x - y‖ ^ 2 / (2 * t)) / T))

/-- Defining formula for `diffusionPotential`. -/
theorem diffusionPotential_def (G : EuclideanSpace ℝ (Fin d) → ℝ) (t T : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    diffusionPotential G t T x =
      -T * Real.log (∫ y : EuclideanSpace ℝ (Fin d),
        Real.exp ((-G y - ‖x - y‖ ^ 2 / (2 * t)) / T)) := by
  unfold diffusionPotential
  rfl

end PotentialsAndGibbs

/-! ### Diffusion at Absolute Zero (Algorithm 1) -/

section Algorithm

variable {d : ℕ}

/-- The drift $\nabla U^t(x) = \nabla F(x) + \frac{1}{t}(x - \mathrm{prox}_{t G}(x))$ used in the
unadjusted Langevin update of Diffusion at Absolute Zero. -/
@[nolint defsWithUnderscore]
def dazDrift (F G : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∇ F x + (1 / t) • (x - proxPoint G t x)

/-- Defining formula for `dazDrift`. -/
theorem dazDrift_def (F G : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dazDrift F G t x = ∇ F x + (1 / t) • (x - proxPoint G t x) := by
  unfold dazDrift
  rfl

/-- One unadjusted Langevin step of Diffusion at Absolute Zero (Algorithm 1, line 4):
$X_{k+1}^n = X_k^n - \tau_n \nabla F(X_k^n) -
\frac{\tau_n}{t_n}(X_k^n - \mathrm{prox}_{t_n G}(X_k^n)) + \sqrt{2 \tau_n} Z$. -/
@[nolint defsWithUnderscore]
def dazStep (F G : EuclideanSpace ℝ (Fin d) → ℝ) (t τ : ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - τ • dazDrift F G t x + Real.sqrt (2 * τ) • z

/-- Defining formula for `dazStep`. -/
theorem dazStep_def (F G : EuclideanSpace ℝ (Fin d) → ℝ) (t τ : ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    dazStep F G t τ x z =
      x - τ • (∇ F x + (1 / t) • (x - proxPoint G t x)) + Real.sqrt (2 * τ) • z := by
  unfold dazStep dazDrift
  rfl

/-- Inner Langevin chain $(X_k^n)_{k \ge 0}$ at Moreau level $t$ and step size $\tau$ driven by
noise sequence $(Z_k)_{k \ge 0}$ (Algorithm 1, lines 2–5). -/
@[nolint defsWithUnderscore]
def dazInnerChain (F G : EuclideanSpace ℝ (Fin d) → ℝ) (t τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Z : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | k + 1 => dazStep F G t τ (dazInnerChain F G t τ x₀ Z k) (Z k)

/-- Initial state of `dazInnerChain`. -/
@[simp, grind =]
theorem dazInnerChain_zero (F G : EuclideanSpace ℝ (Fin d) → ℝ) (t τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Z : ℕ → EuclideanSpace ℝ (Fin d)) :
    dazInnerChain F G t τ x₀ Z 0 = x₀ := by
  unfold dazInnerChain
  rfl

/-- Recursive transition of `dazInnerChain`. -/
@[simp, grind =]
theorem dazInnerChain_succ (F G : EuclideanSpace ℝ (Fin d) → ℝ) (t τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Z : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    dazInnerChain F G t τ x₀ Z (k + 1) =
      dazStep F G t τ (dazInnerChain F G t τ x₀ Z k) (Z k) := by
  cases k <;> unfold dazInnerChain <;> rfl

/-- Full annealed Diffusion at Absolute Zero iteration across $N$ decreasing Moreau levels
$t_N, \dots, t_1$ and step sizes $\tau_N, \dots, \tau_1$ with $K$ inner steps per level and
warm-start handoff $X_0^{n-1} = X_K^n$ (Algorithm 1, lines 1–7). After $m$ outer stages
($0 \le m \le N$), stage $N - m + 1$ has just completed, yielding $X_0^{N - m}$. -/
@[nolint defsWithUnderscore]
def dazAnnealedChain (F G : EuclideanSpace ℝ (Fin d) → ℝ) (tSched τSched : ℕ → ℝ)
    (N K : ℕ) (xInit : EuclideanSpace ℝ (Fin d))
    (Z : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => xInit
  | m + 1 =>
      dazInnerChain F G (tSched (N - m)) (τSched (N - m))
        (dazAnnealedChain F G tSched τSched N K xInit Z m) (Z (N - m)) K

/-- Initial state of `dazAnnealedChain`. -/
@[simp, grind =]
theorem dazAnnealedChain_zero (F G : EuclideanSpace ℝ (Fin d) → ℝ) (tSched τSched : ℕ → ℝ)
    (N K : ℕ) (xInit : EuclideanSpace ℝ (Fin d)) (Z : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) :
    dazAnnealedChain F G tSched τSched N K xInit Z 0 = xInit := by
  unfold dazAnnealedChain
  rfl

/-- Stage transition of `dazAnnealedChain` executing stage $n = N - m$. -/
@[simp, grind =]
theorem dazAnnealedChain_succ (F G : EuclideanSpace ℝ (Fin d) → ℝ) (tSched τSched : ℕ → ℝ)
    (N K : ℕ) (xInit : EuclideanSpace ℝ (Fin d)) (Z : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
    (m : ℕ) :
    dazAnnealedChain F G tSched τSched N K xInit Z (m + 1) =
      dazInnerChain F G (tSched (N - m)) (τSched (N - m))
        (dazAnnealedChain F G tSched τSched N K xInit Z m) (Z (N - m)) K := by
  cases m <;> unfold dazAnnealedChain <;> rfl

/-- Standard $d$-dimensional Gaussian distribution $\mathcal{N}(0, I_d)$ on
`EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
def stdGaussian (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1).map (WithLp.toLp 2)

/-- Defining formula for `stdGaussian`. -/
theorem stdGaussian_def (d : ℕ) :
    stdGaussian d =
      (Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1).map (WithLp.toLp 2) := by
  unfold stdGaussian
  rfl

/-- `stdGaussian d` is a probability measure. -/
instance instIsProbabilityMeasureStdGaussian (d : ℕ) :
    IsProbabilityMeasure (stdGaussian d) := by
  rw [stdGaussian]
  exact inferInstance

/-- One-step Markov transition kernel of Diffusion at Absolute Zero at Moreau parameter $t$
and step size $\tau$, pushing $Z \sim \mathcal{N}(0, I_d)$ through `dazStep F G t τ x`. -/
@[nolint defsWithUnderscore]
def dazStepKernel (F G : EuclideanSpace ℝ (Fin d) → ℝ) (t τ : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.eulerMaruyamaUlaKernel (dazDrift F G t) τ

/-- `dazStepKernel F G t τ` is a Markov kernel. -/
instance instIsMarkovKernelDazStepKernel (F G : EuclideanSpace ℝ (Fin d) → ℝ) (t τ : ℝ) :
    ProbabilityTheory.IsMarkovKernel (dazStepKernel F G t τ) :=
  ProbabilityTheory.instIsMarkovKernelEulerMaruyamaUlaKernel (dazDrift F G t) τ

/-- When `dazDrift F G t` is measurable and `0 ≤ τ`, `dazStepKernel F G t τ x` is the
pushforward of `stdGaussian d` under the ULA update `dazStep F G t τ x`. -/
theorem dazStepKernel_apply {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t τ : ℝ}
    (hm : Measurable (dazDrift F G t)) (hτ : 0 ≤ τ) (x : EuclideanSpace ℝ (Fin d)) :
    dazStepKernel F G t τ x = (stdGaussian d).map (dazStep F G t τ x) := by
  rw [dazStepKernel, ProbabilityTheory.eulerMaruyamaUlaKernel_apply hm τ x,
    ProbabilityTheory.ulaGaussianNoise_eq_map_sqrt hτ, ← stdGaussian]
  have hmeas_smul : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (2 * τ) • z) :=
    (continuous_const_smul _).measurable
  have hmeas_step :
      Measurable (ProbabilityTheory.ulaStep (dazDrift F G t) τ x) :=
    continuous_const.sub continuous_const |>.add continuous_id |>.measurable
  rw [Measure.map_map hmeas_step hmeas_smul]
  rfl

/-- Outer stage index $n = N, \dots, 1$ corresponding to global inner-loop step $j \ge 0$
with $K$ inner steps per stage: `dazStageIndex N K j = N - j / K`. -/
@[nolint defsWithUnderscore]
def dazStageIndex (N K j : ℕ) : ℕ := N - j / K

/-- Defining formula for `dazStageIndex`. -/
theorem dazStageIndex_def (N K j : ℕ) : dazStageIndex N K j = N - j / K := by
  unfold dazStageIndex
  rfl

/-- Time-inhomogeneous Markov transition kernel sequence of Algorithm 1 across stages
$n = N, \dots, 1$ with $K$ inner Langevin steps per stage. -/
@[nolint defsWithUnderscore]
def dazScheduleKernel (F G : EuclideanSpace ℝ (Fin d) → ℝ) (tSched τSched : ℕ → ℝ)
    (N K : ℕ) (j : ℕ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  dazStepKernel F G (tSched (dazStageIndex N K j)) (τSched (dazStageIndex N K j))

/-- Defining formula for `dazScheduleKernel`. -/
theorem dazScheduleKernel_def (F G : EuclideanSpace ℝ (Fin d) → ℝ) (tSched τSched : ℕ → ℝ)
    (N K j : ℕ) :
    dazScheduleKernel F G tSched τSched N K j =
      dazStepKernel F G (tSched (dazStageIndex N K j)) (τSched (dazStageIndex N K j)) := by
  unfold dazScheduleKernel
  rfl

/-- Every step kernel in `dazScheduleKernel` is a Markov kernel. -/
instance instIsMarkovKernelDazScheduleKernel (F G : EuclideanSpace ℝ (Fin d) → ℝ)
    (tSched τSched : ℕ → ℝ) (N K j : ℕ) :
    ProbabilityTheory.IsMarkovKernel (dazScheduleKernel F G tSched τSched N K j) :=
  instIsMarkovKernelDazStepKernel F G _ _

/-- Path law of the Gaussian-driven Diffusion at Absolute Zero Markov chain starting from
initial distribution $\nu_0$ and executing outer stages $n = N, \dots, 1$ with $K$ inner steps
per stage (Algorithm 1). -/
@[nolint defsWithUnderscore]
def dazMarkovLaw (F G : EuclideanSpace ℝ (Fin d) → ℝ) (tSched τSched : ℕ → ℝ)
    (N K : ℕ) (ν₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (ℕ → EuclideanSpace ℝ (Fin d)) :=
  PaperLib.ProbabilityTheory.inhomogMarkovLaw ν₀ (dazScheduleKernel F G tSched τSched N K)

/-- Defining formula for `dazMarkovLaw`. -/
theorem dazMarkovLaw_def (F G : EuclideanSpace ℝ (Fin d) → ℝ) (tSched τSched : ℕ → ℝ)
    (N K : ℕ) (ν₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    dazMarkovLaw F G tSched τSched N K ν₀ =
      PaperLib.ProbabilityTheory.inhomogMarkovLaw ν₀ (dazScheduleKernel F G tSched τSched N K) := by
  unfold dazMarkovLaw
  rfl

/-- Sample-path process of the Gaussian-driven Diffusion at Absolute Zero Markov chain from
initial state `x₀` and innovation sequence `Z : ℕ → EuclideanSpace ℝ (Fin d)` across stages
$n = N, \dots, 1$ with $K$ inner steps per stage (Algorithm 1). -/
@[nolint defsWithUnderscore]
def dazProcess (F G : EuclideanSpace ℝ (Fin d) → ℝ) (tSched τSched : ℕ → ℝ)
    (N K : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    (Z : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | j + 1 =>
      dazStep F G (tSched (dazStageIndex N K j)) (τSched (dazStageIndex N K j))
        (dazProcess F G tSched τSched N K x₀ Z j) (Z j)

/-- Initial state of `dazProcess`. -/
@[simp]
theorem dazProcess_zero (F G : EuclideanSpace ℝ (Fin d) → ℝ) (tSched τSched : ℕ → ℝ)
    (N K : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (Z : ℕ → EuclideanSpace ℝ (Fin d)) :
    dazProcess F G tSched τSched N K x₀ Z 0 = x₀ := by
  unfold dazProcess
  rfl

/-- One-step transition of `dazProcess` at global step `j`. -/
@[simp]
theorem dazProcess_succ (F G : EuclideanSpace ℝ (Fin d) → ℝ) (tSched τSched : ℕ → ℝ)
    (N K : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (Z : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    dazProcess F G tSched τSched N K x₀ Z (j + 1) =
      dazStep F G (tSched (dazStageIndex N K j)) (τSched (dazStageIndex N K j))
        (dazProcess F G tSched τSched N K x₀ Z j) (Z j) := by
  cases j <;> unfold dazProcess <;> rfl

/-- At stage boundaries $j = m K$ ($0 \le m \le N$, $0 < K$), `dazProcess` coincides with the
backward-annealed recursion `dazAnnealedChain` over $n = N, \dots, 1$. -/
theorem dazProcess_stage_mul_eq_dazAnnealedChain (F G : EuclideanSpace ℝ (Fin d) → ℝ)
    (tSched τSched : ℕ → ℝ) (N K : ℕ) (hK : 0 < K)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Z : ℕ → EuclideanSpace ℝ (Fin d)) :
    ∀ {m : ℕ}, m ≤ N →
      dazProcess F G tSched τSched N K x₀ Z (m * K) =
        dazAnnealedChain F G tSched τSched N K x₀ (fun n k ↦ Z ((N - n) * K + k)) m := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hinner : ∀ k : ℕ, k ≤ K →
        dazProcess F G tSched τSched N K x₀ Z (m * K + k) =
          dazInnerChain F G (tSched (N - m)) (τSched (N - m))
            (dazAnnealedChain F G tSched τSched N K x₀
              (fun n k ↦ Z ((N - n) * K + k)) m)
            (fun k ↦ Z (m * K + k)) k := by
      intro k hk
      induction k with
      | zero =>
        simpa using ih (Nat.le_of_succ_le hm)
      | succ k ihk =>
        have hk_lt : k < K := hk
        have hidx : dazStageIndex N K (m * K + k) = N - m := by
          rw [dazStageIndex]
          have hdiv : (m * K + k) / K = m := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hK,
              Nat.div_eq_of_lt hk_lt, Nat.zero_add]
          rw [hdiv]
        rw [← Nat.add_assoc, dazProcess_succ, hidx, ihk (Nat.le_of_succ_le hk),
          dazInnerChain_succ]
    have hsub : N - (N - m) = m := Nat.sub_sub_self (Nat.le_of_succ_le hm)
    have hK_eq := hinner K le_rfl
    rw [Nat.succ_mul, dazAnnealedChain_succ, hK_eq]
    congr 1
    funext k
    rw [hsub]

private theorem measurable_dazStep_uncurry {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t τ : ℝ}
    (hm : Measurable (dazDrift F G t)) :
    Measurable (Function.uncurry (dazStep F G t τ)) := by
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.1 - τ • dazDrift F G t p.1) :=
    measurable_fst.sub ((hm.comp measurable_fst).const_smul τ)
  have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (2 * τ) • p.2) :=
    measurable_snd.const_smul (Real.sqrt (2 * τ))
  change Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.1 - τ • dazDrift F G t p.1 + Real.sqrt (2 * τ) • p.2)
  exact h1.add h2

/-- **Gaussian-driven Markov law of Algorithm 1**: if `X₀ ~ ν₀` and `Z j ~ N(0, I_d)` are
independent, with measurable drifts and nonnegative step sizes, then `dazProcess` has path law
`dazMarkovLaw F G tSched τSched N K ν₀`. -/
theorem hasLaw_dazProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : EuclideanSpace ℝ (Fin d) → ℝ} {tSched τSched : ℕ → ℝ} {N K : ℕ}
    {ν₀ : Measure (EuclideanSpace ℝ (Fin d))} {X₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀_meas : Measurable X₀) (hZ_meas : ∀ j : ℕ, Measurable (Z j))
    (hX₀ : ProbabilityTheory.HasLaw X₀ ν₀ P)
    (hZ : ∀ j : ℕ, ProbabilityTheory.HasLaw (Z j) (stdGaussian d) P)
    (hindep : ProbabilityTheory.iIndepFun
      (fun i ω ↦ match i with | 0 => X₀ ω | j + 1 => Z j ω) P)
    (hdrift : ∀ n : ℕ, Measurable (dazDrift F G (tSched n)))
    (hτ : ∀ n : ℕ, 0 ≤ τSched n) :
    ProbabilityTheory.HasLaw
      (fun ω ↦ dazProcess F G tSched τSched N K (X₀ ω) (fun j ↦ Z j ω))
      (dazMarkovLaw F G tSched τSched N K ν₀) P := by
  let U : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun i ω ↦ match i with | 0 => X₀ ω | j + 1 => Z j ω
  have hU_meas : ∀ i : ℕ, Measurable (U i) := by
    rintro (_ | j)
    · exact hX₀_meas
    · exact hZ_meas j
  let ρ : ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ match i with | 0 => ν₀ | _ + 1 => stdGaussian d
  have hlaw : ∀ i : ℕ, ProbabilityTheory.HasLaw (U i) (ρ i) P := by
    rintro (_ | j)
    · exact hX₀
    · exact hZ j
  let f : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) :=
    fun j ↦
      dazStep F G (tSched (dazStageIndex N K j)) (τSched (dazStageIndex N K j))
  have hf_meas : ∀ j : ℕ, Measurable (Function.uncurry (f j)) := fun j ↦
    measurable_dazStep_uncurry (hdrift (dazStageIndex N K j))
  have hg_map : (ρ 0).map id = ν₀ := Measure.map_id
  have hf_map : ∀ j x, (ρ (j + 1)).map (f j x) = dazScheduleKernel F G tSched τSched N K j x := by
    intro j x
    exact (dazStepKernel_apply (hdrift (dazStageIndex N K j))
      (hτ (dazStageIndex N K j)) x).symm
  have hres := PaperLib.ProbabilityTheory.hasLaw_inhomogRandomizedChain_of_law
    measurable_id hf_meas hU_meas hindep hlaw ν₀
    (dazScheduleKernel F G tSched τSched N K) hg_map hf_map
  have heq : (fun ω ↦ dazProcess F G tSched τSched N K (X₀ ω) (fun j ↦ Z j ω)) =
      fun ω ↦ PaperLib.ProbabilityTheory.inhomogRandomizedChain id f (fun i ↦ U i ω) := by
    funext ω j
    induction j with
    | zero =>
      rw [dazProcess_zero, PaperLib.ProbabilityTheory.inhomogRandomizedChain_zero]
      rfl
    | succ j ih =>
      rw [dazProcess_succ, PaperLib.ProbabilityTheory.inhomogRandomizedChain_succ, ih]
  rw [heq]
  exact hres

end Algorithm

/-! ### Standing Assumptions (Assumption 1) -/

section Assumptions

variable {d : ℕ}

/-- The extended-real regular subgradient norm envelope
$\phi(s) \coloneqq \sup \{ \|p\| \mid \|x\| \le s,\, p \in \hat{\partial} G(x) \} \in [0, \infty]$
from Assumption 1(4) (line 131). -/
@[nolint defsWithUnderscore]
def eSubgradGrowth (G : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ⨆ (p : EuclideanSpace ℝ (Fin d))
    (_ : ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ s ∧ p ∈ Optimization.regularSubdifferential G x),
    ENNReal.ofReal ‖p‖

/-- Defining formula for `eSubgradGrowth`. -/
theorem eSubgradGrowth_def (G : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) :
    eSubgradGrowth G s =
      ⨆ (p : EuclideanSpace ℝ (Fin d))
        (_ : ∃ x : EuclideanSpace ℝ (Fin d),
          ‖x‖ ≤ s ∧ p ∈ Optimization.regularSubdifferential G x),
        ENNReal.ofReal ‖p‖ := by
  unfold eSubgradGrowth
  rfl

/-- Monotonicity of `eSubgradGrowth G` on `ℝ`. -/
theorem eSubgradGrowth_mono (G : EuclideanSpace ℝ (Fin d) → ℝ) :
    Monotone (eSubgradGrowth G) := by
  intro s₁ s₂ hs₁₂
  rw [eSubgradGrowth_def, eSubgradGrowth_def]
  refine iSup₂_le fun p ⟨x, hx, hp⟩ ↦ ?_
  exact le_iSup₂_of_le p ⟨x, hx.trans hs₁₂, hp⟩ le_rfl

/-- The real-valued regular subgradient norm envelope
$\phi(s) \coloneqq \sup \{ \|p\| \mid \|x\| \le s,\, p \in \hat{\partial} G(x) \}$
from Assumption 1(4) (line 131). -/
@[nolint defsWithUnderscore]
def subgradGrowth (G : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) : ℝ :=
  sSup (norm '' {p : EuclideanSpace ℝ (Fin d) |
    ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ s ∧ p ∈ Optimization.regularSubdifferential G x})

/-- Defining formula for `subgradGrowth`. -/
theorem subgradGrowth_def (G : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) :
    subgradGrowth G s = sSup (norm '' {p : EuclideanSpace ℝ (Fin d) |
      ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ s ∧ p ∈ Optimization.regularSubdifferential G x}) := by
  unfold subgradGrowth
  rfl

/-- Nonnegativity of `subgradGrowth G s` for all `s : ℝ`. -/
theorem subgradGrowth_nonneg (G : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) :
    0 ≤ subgradGrowth G s := by
  rw [subgradGrowth_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨p, _, rfl⟩
  exact norm_nonneg p

/-- Standing regularity, coercivity, single-valued proximal locus, radial proximal contraction,
and regular subgradient integrability assumptions on $F, G : \mathbb{R}^d \to \mathbb{R}$ and
$t_{\max} > 0$ (Assumption 1, lines 125–134). -/
structure DazAssumptions (F G : EuclideanSpace ℝ (Fin d) → ℝ) (t_max : ℝ) : Prop where
  /-- $F$ is bounded from below (Assumption 1(1)). -/
  bddBelow_F : BddBelow (Set.range F)
  /-- $G$ is bounded from below (Assumption 1(1)). -/
  bddBelow_G : BddBelow (Set.range G)
  /-- The target Boltzmann weight $e^{-(F + G)}$ is Lebesgue integrable (Assumption 1(1)). -/
  integrable_target :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(F x + G x))) volume
  /-- $G$ is continuous on $\mathbb{R}^d$ (Assumption 1(2)). -/
  continuous_G : Continuous G
  /-- $G$ is coercive: $G(x) \to +\infty$ as $\|x\| \to \infty$ (Assumption 1(2)). -/
  coercive_G : Tendsto G (cocompact (EuclideanSpace ℝ (Fin d))) atTop
  /-- Upper threshold $t_{\max} > 0$ on the Moreau parameter (Assumption 1(2)). -/
  ht_max : 0 < t_max
  /-- Single-valuedness of $\mathrm{prox}_{t G}(x)$ for $0 < t < t_{\max}$ (Assumption 1(2)). -/
  prox_subsingleton : ∀ t : ℝ, t ∈ Set.Ioo 0 t_max →
    ∀ x : EuclideanSpace ℝ (Fin d), (proxSet G t x).Subsingleton
  /-- Existence of an outer radius $K > 0$ beyond which $\|\mathrm{prox}_{t G}(x)\| \le \|x\|$
  for all $t \ge 0$ (Assumption 1(3)). -/
  prox_radial_contraction : ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t →
    ∀ x : EuclideanSpace ℝ (Fin d), K ≤ ‖x‖ → ‖proxPoint G t x‖ ≤ ‖x‖
  /-- Square-integrability of $\phi(\|x\|)$ against $e^{-U^{t_{\max}}(x)}$ (Assumption 1(4)). -/
  lintegral_subgradGrowth_lt_top :
    (∫⁻ x : EuclideanSpace ℝ (Fin d),
      eSubgradGrowth G ‖x‖ ^ 2 *
        ENNReal.ofReal (Real.exp (-perturbedPotential F G t_max x))) < ⊤

/-- Almost-everywhere measurability of `F` derived from Assumption 1(1)–(2)
(`integrable_target` and `continuous_G`). -/
theorem DazAssumptions.aemeasurable_F {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t_max : ℝ}
    (hass : DazAssumptions F G t_max) :
    AEMeasurable F volume := by
  have hexp : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(F x + G x))) volume :=
    hass.integrable_target.aestronglyMeasurable.aemeasurable
  have hlog : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ -(F x + G x)) volume := by
    have h := Real.measurable_log.comp_aemeasurable hexp
    simpa [Function.comp_def, Real.log_exp] using h
  have hFG : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ F x + G x) volume := by
    simpa [Function.comp_def, neg_neg] using measurable_neg.comp_aemeasurable hlog
  have hF : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (F x + G x) - G x) volume :=
    hFG.sub hass.continuous_G.measurable.aemeasurable
  simpa using hF

/-- Almost-everywhere strong measurability of `F` derived from Assumption 1(1)–(2). -/
theorem DazAssumptions.aestronglyMeasurable_F {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t_max : ℝ}
    (hass : DazAssumptions F G t_max) :
    AEStronglyMeasurable F volume :=
  hass.aemeasurable_F.aestronglyMeasurable

/-- Finiteness of $\phi(s)$ on every closed ball of radius $s \ge 0$ derived from
Assumption 1(4). -/
theorem DazAssumptions.bddAbove_subgrad {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t_max : ℝ}
    (hass : DazAssumptions F G t_max) (s : ℝ) (_hs : 0 ≤ s) :
    BddAbove (norm '' {p : EuclideanSpace ℝ (Fin d) |
      ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ s ∧ p ∈ Optimization.regularSubdifferential G x}) := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨0, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    have hp0 : p = 0 := Subsingleton.elim p 0
    simp [hp0]
  · by_contra hnb
    have htop_s : eSubgradGrowth G s = ⊤ := by
      by_contra hne_top
      obtain ⟨N, hN⟩ := exists_nat_gt (eSubgradGrowth G s).toReal
      have hN_not_ub : ¬ ((N : ℝ) ∈ upperBounds (norm '' {p : EuclideanSpace ℝ (Fin d) |
          ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ s ∧
            p ∈ Optimization.regularSubdifferential G x})) :=
        fun hub ↦ hnb ⟨N, hub⟩
      simp only [upperBounds, mem_ofPred_eq, not_forall, not_le] at hN_not_ub
      obtain ⟨_, ⟨p, ⟨x, hx, hp⟩, rfl⟩, hNp⟩ := hN_not_ub
      have hle : ENNReal.ofReal ‖p‖ ≤ eSubgradGrowth G s := by
        rw [eSubgradGrowth_def]
        exact le_iSup₂_of_le p ⟨x, hx, hp⟩ le_rfl
      have hle_real : ‖p‖ ≤ (eSubgradGrowth G s).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hne_top).1 hle
      linarith
    let U : Set (EuclideanSpace ℝ (Fin d)) := {x | s < ‖x‖}
    have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
    have hne_fin : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (Classical.arbitrary (Fin d)) 1
    have hU_ne : U.Nonempty := by
      refine ⟨(s + 1) • e₀, ?_⟩
      change s < ‖(s + 1) • e₀‖
      have hs1 : 0 < s + 1 := by linarith
      rw [norm_smul, Real.norm_of_nonneg hs1.le, show ‖e₀‖ = 1 by simp [e₀], mul_one]
      linarith
    have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
    have hlint_top :
        (∫⁻ x : EuclideanSpace ℝ (Fin d),
          eSubgradGrowth G ‖x‖ ^ 2 *
            ENNReal.ofReal (Real.exp (-perturbedPotential F G t_max x))) = ⊤ := by
      rw [← top_le_iff]
      calc ⊤ = ⊤ * volume U := (ENNReal.top_mul hU_pos.ne').symm
        _ = ∫⁻ _ in U, (⊤ : ℝ≥0∞) := (setLIntegral_const U ⊤).symm
        _ ≤ ∫⁻ x in U,
              eSubgradGrowth G ‖x‖ ^ 2 *
                ENNReal.ofReal (Real.exp (-perturbedPotential F G t_max x)) := by
            refine setLIntegral_mono' hU_open.measurableSet fun x hx ↦ ?_
            have hge : eSubgradGrowth G s ≤ eSubgradGrowth G ‖x‖ :=
              eSubgradGrowth_mono G (le_of_lt hx)
            rw [htop_s, top_le_iff] at hge
            have hexp_pos : 0 < ENNReal.ofReal (Real.exp (-perturbedPotential F G t_max x)) :=
              ENNReal.ofReal_pos.2 (Real.exp_pos _)
            rw [hge, ENNReal.top_pow two_ne_zero, ENNReal.top_mul hexp_pos.ne']
        _ ≤ ∫⁻ x : EuclideanSpace ℝ (Fin d),
              eSubgradGrowth G ‖x‖ ^ 2 *
                ENNReal.ofReal (Real.exp (-perturbedPotential F G t_max x)) :=
            setLIntegral_le_lintegral _ _
    exact absurd hlint_top hass.lintegral_subgradGrowth_lt_top.ne

/-- Monotonicity of `subgradGrowth G` on `[0, ∞)` under Assumption 1. -/
theorem subgradGrowth_mono {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t_max : ℝ}
    (hass : DazAssumptions F G t_max) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) :
    subgradGrowth G s₁ ≤ subgradGrowth G s₂ := by
  let S₁ := norm '' {p : EuclideanSpace ℝ (Fin d) |
    ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ s₁ ∧ p ∈ Optimization.regularSubdifferential G x}
  by_cases hne : S₁.Nonempty
  · rw [subgradGrowth_def, subgradGrowth_def]
    refine csSup_le_csSup (hass.bddAbove_subgrad s₂ (hs₁.trans hs₁₂)) hne ?_
    rintro _ ⟨p, ⟨x, hx, hp⟩, rfl⟩
    exact ⟨p, ⟨x, hx.trans hs₁₂, hp⟩, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0 : subgradGrowth G s₁ = 0 := by
      rw [subgradGrowth_def]
      change sSup S₁ = 0
      rw [hne, Real.sSup_empty]
    rw [h0]
    exact subgradGrowth_nonneg G s₂

/-- Global monotonicity of `subgradGrowth G` on `ℝ` under Assumption 1. -/
theorem DazAssumptions.monotone_subgradGrowth {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t_max : ℝ}
    (hass : DazAssumptions F G t_max) :
    Monotone (subgradGrowth G) := by
  intro s₁ s₂ hs₁₂
  by_cases hs₂ : 0 ≤ s₂
  · by_cases hs₁ : 0 ≤ s₁
    · exact subgradGrowth_mono hass hs₁ hs₁₂
    · have hemp : {p : EuclideanSpace ℝ (Fin d) |
          ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ s₁ ∧
            p ∈ Optimization.regularSubdifferential G x} = ∅ := by
        ext p
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro x hx _
        linarith [norm_nonneg x]
      rw [subgradGrowth_def, hemp, Set.image_empty, Real.sSup_empty]
      exact subgradGrowth_nonneg G s₂
  · have hemp : {p : EuclideanSpace ℝ (Fin d) |
        ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ s₁ ∧
          p ∈ Optimization.regularSubdifferential G x} = ∅ := by
      ext p
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x hx _
      linarith [norm_nonneg x]
    rw [subgradGrowth_def, hemp, Set.image_empty, Real.sSup_empty]
    exact subgradGrowth_nonneg G s₂

/-- Equivalence between `ENNReal.ofReal (subgradGrowth G s)` and `eSubgradGrowth G s` for
`0 ≤ s` under Assumption 1. -/
theorem DazAssumptions.ofReal_subgradGrowth_eq {F G : EuclideanSpace ℝ (Fin d) → ℝ} {t_max : ℝ}
    (hass : DazAssumptions F G t_max) {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal (subgradGrowth G s) = eSubgradGrowth G s := by
  refine le_antisymm ?_ ?_
  · rw [ENNReal.ofReal_le_iff_le_toReal]
    · by_cases hne : (norm '' {p : EuclideanSpace ℝ (Fin d) |
          ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ s ∧
            p ∈ Optimization.regularSubdifferential G x}).Nonempty
      · rw [subgradGrowth_def]
        refine csSup_le hne ?_
        rintro _ ⟨p, ⟨x, hx, hp⟩, rfl⟩
        have hle : ENNReal.ofReal ‖p‖ ≤ eSubgradGrowth G s := by
          rw [eSubgradGrowth_def]
          exact le_iSup₂_of_le p ⟨x, hx, hp⟩ le_rfl
        have htop_ne : eSubgradGrowth G s ≠ ⊤ := by
          obtain ⟨M, hM⟩ := hass.bddAbove_subgrad s hs
          have hub : eSubgradGrowth G s ≤ ENNReal.ofReal M := by
            rw [eSubgradGrowth_def]
            refine iSup₂_le fun q ⟨y, hy, hq⟩ ↦ ENNReal.ofReal_le_ofReal (hM ⟨q, ⟨y, hy, hq⟩, rfl⟩)
          exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hub
        exact (ENNReal.ofReal_le_iff_le_toReal htop_ne).1 hle
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [subgradGrowth_def, hne, Real.sSup_empty]
        exact ENNReal.toReal_nonneg
    · obtain ⟨M, hM⟩ := hass.bddAbove_subgrad s hs
      have hub : eSubgradGrowth G s ≤ ENNReal.ofReal M := by
        rw [eSubgradGrowth_def]
        refine iSup₂_le fun q ⟨y, hy, hq⟩ ↦ ENNReal.ofReal_le_ofReal (hM ⟨q, ⟨y, hy, hq⟩, rfl⟩)
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hub
  · rw [eSubgradGrowth_def]
    refine iSup₂_le fun p ⟨x, hx, hp⟩ ↦ ENNReal.ofReal_le_ofReal ?_
    rw [subgradGrowth_def]
    exact le_csSup (hass.bddAbove_subgrad s hs) ⟨p, ⟨x, hx, hp⟩, rfl⟩

end Assumptions

end Papers.arxiv_2502_01358
