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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Definitions, Algorithm, and Standing Assumptions for Diffusion at Absolute Zero

This module formalizes the core mathematical definitions, the Diffusion at Absolute Zero (DAZ)
annealed Langevin scheme, the tempered soft-minimum diffusion potential, and the standing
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
  `Papers.arxiv_2502_01358.dazInnerChain`, `Papers.arxiv_2502_01358.dazAnnealedChain`:
  the drift, single ULA transition, inner Markov chain iterates, and multi-stage annealed schedule
  of Diffusion at Absolute Zero.
* `Papers.arxiv_2502_01358.diffusionPotential`: the tempered soft-minimum potential $G_T^t(x)$
  connecting DAZ to denoising score matching.
* `Papers.arxiv_2502_01358.subgradGrowth` and `Papers.arxiv_2502_01358.DazAssumptions`:
  the regular subgradient growth function $\phi(s)$ and standing assumptions.

## Source correspondence

Read against `main.tex` (`arXiv:2502.01358`):

* `\label{eq:potential}` (lines 59–61), `\label{eq:moreau}` (lines 89–98):
  `moreauPotential`, `proxSet`, `proxPoint`, `perturbedPotential`, `perturbedPartition`,
  `perturbedGibbs`.
* `\label{algo}` (lines 99–115): `dazDrift`, `dazStep`, `dazInnerChain`, `dazAnnealedChain`.
* `\label{ass}` (lines 125–134): `subgradGrowth`, `DazAssumptions`.
* `\label{eq:diff_pot}` (lines 254–256): `diffusionPotential`.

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
def dazDrift (F G : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∇ F x + (1 / t) • (x - proxPoint G t x)

/-- Defining formula for `dazDrift`. -/
theorem dazDrift_def (F G : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dazDrift F G t x = ∇ F x + (1 / t) • (x - proxPoint G t x) := by
  unfold dazDrift
  rfl

/-- One unadjusted Langevin step of Diffusion at Absolute Zero (`\label{algo}`, line 4):
$X_{k+1}^n = X_k^n - \tau_n \nabla F(X_k^n) -
\frac{\tau_n}{t_n}(X_k^n - \mathrm{prox}_{t_n G}(X_k^n)) + \sqrt{2 \tau_n} Z$. -/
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
noise sequence $(Z_k)_{k \ge 0}$ (`\label{algo}`, lines 2–5). -/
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
warm-start handoff $X_0^{n-1} = X_K^n$ (`\label{algo}`, lines 1–7). -/
def dazAnnealedChain (F G : EuclideanSpace ℝ (Fin d) → ℝ) (tSched τSched : ℕ → ℝ) (K : ℕ)
    (xInit : EuclideanSpace ℝ (Fin d)) (Z : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => xInit
  | m + 1 =>
      dazInnerChain F G (tSched (m + 1)) (τSched (m + 1))
        (dazAnnealedChain F G tSched τSched K xInit Z m) (Z (m + 1)) K

/-- Initial state of `dazAnnealedChain`. -/
@[simp, grind =]
theorem dazAnnealedChain_zero (F G : EuclideanSpace ℝ (Fin d) → ℝ) (tSched τSched : ℕ → ℝ) (K : ℕ)
    (xInit : EuclideanSpace ℝ (Fin d)) (Z : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) :
    dazAnnealedChain F G tSched τSched K xInit Z 0 = xInit := by
  unfold dazAnnealedChain
  rfl

/-- Stage transition of `dazAnnealedChain`. -/
@[simp, grind =]
theorem dazAnnealedChain_succ (F G : EuclideanSpace ℝ (Fin d) → ℝ) (tSched τSched : ℕ → ℝ) (K : ℕ)
    (xInit : EuclideanSpace ℝ (Fin d)) (Z : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    dazAnnealedChain F G tSched τSched K xInit Z (m + 1) =
      dazInnerChain F G (tSched (m + 1)) (τSched (m + 1))
        (dazAnnealedChain F G tSched τSched K xInit Z m) (Z (m + 1)) K := by
  cases m <;> unfold dazAnnealedChain <;> rfl

end Algorithm

/-! ### Standing Assumptions (Assumption 1) -/

section Assumptions

variable {d : ℕ}

/-- The regular subgradient norm envelope
$\phi(s) \coloneqq \sup \{ \|p\| \mid \|x\| \le s,\, p \in \hat{\partial} G(x) \}$
from Assumption 1(4) (`\label{ass}`, line 131). -/
def subgradGrowth (G : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) : ℝ :=
  sSup (norm '' {p : EuclideanSpace ℝ (Fin d) |
    ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ s ∧ p ∈ Optimization.regularSubdifferential G x})

/-- Defining formula for `subgradGrowth`. -/
theorem subgradGrowth_def (G : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) :
    subgradGrowth G s = sSup (norm '' {p : EuclideanSpace ℝ (Fin d) |
      ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ s ∧ p ∈ Optimization.regularSubdifferential G x}) := by
  unfold subgradGrowth
  rfl

/-- Standing regularity, coercivity, single-valued proximal locus, radial proximal contraction,
and regular subgradient integrability assumptions on $F, G : \mathbb{R}^d \to \mathbb{R}$ and
$t_{\max} > 0$ (`\label{ass}`, lines 125–134). -/
structure DazAssumptions (F G : EuclideanSpace ℝ (Fin d) → ℝ) (t_max : ℝ) : Prop where
  /-- Measurability of $F$ for Lebesgue integration of $e^{-U^t}$. -/
  measurable_F : Measurable F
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
  /-- Finiteness of $\phi(s)$ on every closed ball of radius $s \ge 0$ (Assumption 1(4)). -/
  bddAbove_subgrad : ∀ s : ℝ, 0 ≤ s →
    BddAbove (norm '' {p : EuclideanSpace ℝ (Fin d) |
      ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ s ∧ p ∈ Optimization.regularSubdifferential G x})
  /-- Square-integrability of $\phi(\|x\|)$ against $e^{-U^{t_{\max}}(x)}$ (Assumption 1(4)). -/
  integrable_subgradGrowth :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      subgradGrowth G ‖x‖ ^ 2 * Real.exp (-perturbedPotential F G t_max x)) volume

end Assumptions

end Papers.arxiv_2502_01358
