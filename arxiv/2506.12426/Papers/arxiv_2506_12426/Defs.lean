module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Ghergu, Nikos I. Kavallaris,
   Yasuhito Miyamoto, "The Gierer-Meinhardt system in the entire space with non-local
   proliferation rates", arXiv:2506.12426, https://arxiv.org/abs/2506.12426, DOI:
   https://doi.org/10.1016/j.jde.2025.113559. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HolderNorm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv

/-!
# Core Definitions and Profiles for the Non-Local Gierer-Meinhardt System

This module develops the foundational definitions, asymptotic equivalence relations, local Hölder
function classes, smooth comparison profiles, non-local convolution operators, kernel decay
hypotheses, and classical solution predicates for the steady-state Gierer-Meinhardt system on
$\mathbb{R}^N$ with non-local proliferation rates (`arXiv:2506.12426v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.12426».selfActivationIndex`,
  `Papers.«arxiv-2506.12426».crossInhibitionIndex`,
  `Papers.«arxiv-2506.12426».turingSigma`,
  `Papers.«arxiv-2506.12426».deathRateExponent`: reaction-kinetic indices $\chi = (p-1)/m$,
  $\delta = q/(s+1)$, $\sigma = mq/((p-1)(s+1))$, and the mortality-curve exponent
  $t = p(s+1)/q - m$.
* `Papers.«arxiv-2506.12426».AsympEquiv`: global two-sided asymptotic comparability $f \simeq g$
  for positive functions on $\mathbb{R}^N$, with equivalence, power, product, and sum closure.
* `Papers.«arxiv-2506.12426».IsLocHolder`: the local Hölder class
  $C^{0,\gamma}_{\mathrm{loc}}(\mathbb{R}^N)$, closed under algebraic operations and real powers of
  strictly positive functions (`Papers.«arxiv-2506.12426».IsLocHolder.rpow_of_pos`).
* `Papers.«arxiv-2506.12426».phiBracket`, `Papers.«arxiv-2506.12426».psiProfile`,
  `Papers.«arxiv-2506.12426».phiProfile`, `Papers.«arxiv-2506.12426».expPowerWeight`,
  `Papers.«arxiv-2506.12426».powerWeight`: the Japanese bracket $\phi(x) = (1 + |x|^2)^{1/2}$,
  smooth barrier profiles $\Psi_{a,b}$ and $\Phi_a$, and decay weights, together with smoothness,
  global Hölder regularity, asymptotic comparability, cocompact decay, and $L^r$ integrability.
* `Papers.«arxiv-2506.12426».kernelConv`, `Papers.«arxiv-2506.12426».expPowerKernel`,
  `Papers.«arxiv-2506.12426».powerKernel`, `Papers.«arxiv-2506.12426».rieszKernel`,
  `Papers.«arxiv-2506.12426».IsAdmissibleKernel`, `Papers.«arxiv-2506.12426».HasExpKernelDecay`,
  `Papers.«arxiv-2506.12426».HasPowerKernelDecay`,
  `Papers.«arxiv-2506.12426».aestronglyMeasurable_of_contDiffOn_compl_zero`: convolution operator
  $J * f$, benchmark kernels, singular/gradient admissibility, and exponential/power decay classes.
* `Papers.«arxiv-2506.12426».IsPositiveClassicalSolution`,
  `Papers.«arxiv-2506.12426».IsSingularEllipticSolution`,
  `Papers.«arxiv-2506.12426».tendsto_cocompact_nhds_zero_iff`: positive classical
  $C^2(\mathbb{R}^N)$ solutions of the non-local Gierer-Meinhardt system and of the auxiliary
  singular elliptic equation $-\Delta w + \mu w = K(x) / w^s$ vanishing at infinity.

## Source correspondence

* Section 1, `\label{tc}`: `selfActivationIndex`, `crossInhibitionIndex`, `turingSigma`.
* Section 2, `\label{GMs}`, `\label{J}`, `\label{Jpm}`, `\label{E}`, `\label{P}`, line 287,
  line 306, `\label{www}`: `IsPositiveClassicalSolution`, `IsAdmissibleKernel`, `kernelConv`,
  `HasExpKernelDecay`, `HasPowerKernelDecay`, `expPowerKernel`, `powerKernel`, `rieszKernel`,
  `AsympEquiv`, `deathRateExponent`, `IsSingularEllipticSolution`.
* Section 3, `\label{fab}`: `phiBracket`, `psiProfile`.
* Section 5, `\label{fi}`: `phiProfile`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_12426

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set
open scoped NNReal ENNReal Topology

/-! ### 1. Reaction-kinetic indices and exponents -/

/-- The net self-activation index $\chi := (p - 1) / m$ of the Gierer-Meinhardt reaction terms. -/
def selfActivationIndex (p m : ℝ) : ℝ := (p - 1) / m

/-- Function-level unfolding of `selfActivationIndex`. -/
theorem selfActivationIndex_def : selfActivationIndex = fun p m ↦ (p - 1) / m := by rfl

@[simp, grind =]
theorem selfActivationIndex_apply (p m : ℝ) : selfActivationIndex p m = (p - 1) / m := by rfl

/-- The net cross-inhibition index $\delta := q / (s + 1)$ of the Gierer-Meinhardt reaction
terms. -/
def crossInhibitionIndex (q s : ℝ) : ℝ := q / (s + 1)

/-- Function-level unfolding of `crossInhibitionIndex`. -/
theorem crossInhibitionIndex_def : crossInhibitionIndex = fun q s ↦ q / (s + 1) := by rfl

@[simp, grind =]
theorem crossInhibitionIndex_apply (q s : ℝ) : crossInhibitionIndex q s = q / (s + 1) := by rfl

/-- The Turing ratio $\sigma := m q / ((p - 1)(s + 1))$; the anti-Turing regime corresponds to
$0 < \sigma \le 1$. -/
def turingSigma (p q m s : ℝ) : ℝ := (m * q) / ((p - 1) * (s + 1))

/-- Function-level unfolding of `turingSigma`. -/
theorem turingSigma_def : turingSigma = fun p q m s ↦ (m * q) / ((p - 1) * (s + 1)) := by rfl

@[simp, grind =]
theorem turingSigma_apply (p q m s : ℝ) :
    turingSigma p q m s = (m * q) / ((p - 1) * (s + 1)) := by rfl

/-- The mortality-threshold exponent $t := p (s + 1) / q - m$ governing $\lambda^t \ge c \mu$. -/
def deathRateExponent (p q m s : ℝ) : ℝ := p * (s + 1) / q - m

/-- Function-level unfolding of `deathRateExponent`. -/
theorem deathRateExponent_def :
    deathRateExponent = fun p q m s ↦ p * (s + 1) / q - m := by rfl

@[simp, grind =]
theorem deathRateExponent_apply (p q m s : ℝ) :
    deathRateExponent p q m s = p * (s + 1) / q - m := by rfl

/-- In the admissible parameter regime $p > 1$, $q > 0$, $m > 0$, $s > -1$, the Turing ratio
$\sigma$ is strictly positive. -/
theorem turingSigma_pos {p q m s : ℝ} (hp : 1 < p) (hq : 0 < q) (hm : 0 < m) (hs : -1 < s) :
    0 < turingSigma p q m s := by
  rw [turingSigma_apply]
  have hp1 : 0 < p - 1 := by linarith
  have hs1 : 0 < s + 1 := by linarith
  positivity

/-- The Turing ratio $\sigma$ equals the quotient $\delta / \chi$ of the cross-inhibition index by
the self-activation index. -/
theorem turingSigma_eq_div (p q m s : ℝ) :
    turingSigma p q m s = crossInhibitionIndex q s / selfActivationIndex p m := by
  rw [turingSigma_apply, crossInhibitionIndex_apply, selfActivationIndex_apply, div_div_div_eq]
  ring

/-- Algebraic decomposition $p(s+1)/q - m = m(\sigma^{-1} - 1) + (s+1)/q$ for $m \ne 0$. -/
theorem deathRateExponent_eq {p q m s : ℝ} (hm : m ≠ 0) :
    deathRateExponent p q m s = m * ((turingSigma p q m s)⁻¹ - 1) + (s + 1) / q := by
  rw [deathRateExponent_apply, turingSigma_apply]
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [inv_div]
    field_simp
    ring

/-- Under the anti-Turing condition $\sigma \le 1$ with $p > 1$, $q > 0$, $m > 0$, $s > -1$, the
mortality-threshold exponent $p(s+1)/q - m$ is strictly positive. -/
theorem deathRateExponent_pos {p q m s : ℝ} (hp : 1 < p) (hq : 0 < q) (hm : 0 < m) (hs : -1 < s)
    (hσ : turingSigma p q m s ≤ 1) : 0 < deathRateExponent p q m s := by
  have hσ_pos : 0 < turingSigma p q m s := turingSigma_pos hp hq hm hs
  have hinv : 1 ≤ (turingSigma p q m s)⁻¹ := (one_le_inv₀ hσ_pos).mpr hσ
  have hs1 : 0 < (s + 1) / q := div_pos (by linarith) hq
  rw [deathRateExponent_eq hm.ne']
  nlinarith

/-! ### 2. Global asymptotic comparability `AsympEquiv` -/

/-- Two real-valued functions $f, g : \mathbb{R}^N \to \mathbb{R}$ are globally asymptotically
comparable ($f \simeq g$) if both are everywhere strictly positive and $f / g$ is bounded between
two positive constants throughout $\mathbb{R}^N$. -/
def AsympEquiv {N : ℕ} (f g : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (∀ x, 0 < f x) ∧ (∀ x, 0 < g x) ∧
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x, c ≤ f x / g x ∧ f x / g x ≤ C

/-- Function-level unfolding of `AsympEquiv`. -/
theorem asympEquiv_def {N : ℕ} :
    AsympEquiv (N := N) = fun f g ↦ (∀ x, 0 < f x) ∧ (∀ x, 0 < g x) ∧
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x, c ≤ f x / g x ∧ f x / g x ≤ C := by rfl

@[simp, grind =]
theorem asympEquiv_iff {N : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℝ} :
    AsympEquiv f g ↔
      (∀ x, 0 < f x) ∧ (∀ x, 0 < g x) ∧
        ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x, c ≤ f x / g x ∧ f x / g x ≤ C := by rfl

/-- Multiplicative-bound characterization of `AsympEquiv` when the reference function `g` is
everywhere strictly positive. -/
theorem asympEquiv_iff_mul_bounds {N : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : ∀ x, 0 < g x) :
    AsympEquiv f g ↔ ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x, c * g x ≤ f x ∧ f x ≤ C * g x := by
  rw [asympEquiv_iff]
  constructor
  · rintro ⟨_, _, c, C, hc, hcC, h⟩
    refine ⟨c, C, hc, hcC, fun x ↦ ?_⟩
    exact ⟨(le_div_iff₀ (hg x)).mp (h x).1, (div_le_iff₀ (hg x)).mp (h x).2⟩
  · rintro ⟨c, C, hc, hcC, h⟩
    refine ⟨fun x ↦ lt_of_lt_of_le (mul_pos hc (hg x)) (h x).1, hg, c, C, hc, hcC, fun x ↦ ?_⟩
    exact ⟨(le_div_iff₀ (hg x)).mpr (h x).1, (div_le_iff₀ (hg x)).mpr (h x).2⟩

namespace AsympEquiv

/-- The left argument of `AsympEquiv f g` is everywhere strictly positive. -/
theorem pos_left {N : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℝ} (h : AsympEquiv f g)
    (x : EuclideanSpace ℝ (Fin N)) : 0 < f x := by
  rw [asympEquiv_iff] at h
  exact h.1 x

/-- The right argument of `AsympEquiv f g` is everywhere strictly positive. -/
theorem pos_right {N : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℝ} (h : AsympEquiv f g)
    (x : EuclideanSpace ℝ (Fin N)) : 0 < g x := by
  rw [asympEquiv_iff] at h
  exact h.2.1 x

/-- Any `AsympEquiv f g` admits strictly ordered positive constants $0 < c < C$ with
$c g(x) \le f(x) \le C g(x)$ on $\mathbb{R}^N$. -/
theorem exists_strict_bounds {N : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℝ} (h : AsympEquiv f g) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ x, c * g x ≤ f x ∧ f x ≤ C * g x := by
  have hg := h.pos_right
  obtain ⟨c, C, hc, hcC, hb⟩ := (asympEquiv_iff_mul_bounds hg).mp h
  refine ⟨c, C + 1, hc, by linarith, fun x ↦ ⟨(hb x).1, ?_⟩⟩
  exact (hb x).2.trans (by nlinarith [hg x])

/-- Reflexivity of `AsympEquiv` on everywhere strictly positive functions. -/
theorem refl_of_pos {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ∀ x, 0 < f x) :
    AsympEquiv f f := by
  rw [asympEquiv_iff_mul_bounds hf]
  exact ⟨1, 1, zero_lt_one, le_rfl, fun x ↦ by simp⟩

/-- Symmetry of `AsympEquiv`. -/
theorem symm {N : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℝ} (h : AsympEquiv f g) :
    AsympEquiv g f := by
  have hf := h.pos_left
  have hg := h.pos_right
  obtain ⟨c, C, hc, hcC, hb⟩ := (asympEquiv_iff_mul_bounds hg).mp h
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  rw [asympEquiv_iff_mul_bounds hf]
  refine ⟨C⁻¹, c⁻¹, inv_pos.mpr hC, inv_anti₀ hc hcC, fun x ↦ ?_⟩
  constructor
  · exact (inv_mul_le_iff₀ hC).mpr (by linarith [(hb x).2])
  · exact (le_inv_mul_iff₀ hc).mpr (by linarith [(hb x).1])

/-- Transitivity of `AsympEquiv`. -/
theorem trans {N : ℕ} {f g k : EuclideanSpace ℝ (Fin N) → ℝ}
    (hfg : AsympEquiv f g) (hgk : AsympEquiv g k) : AsympEquiv f k := by
  have hg := hfg.pos_right
  have hk := hgk.pos_right
  obtain ⟨c₁, C₁, hc₁, hcC₁, hb₁⟩ := (asympEquiv_iff_mul_bounds hg).mp hfg
  obtain ⟨c₂, C₂, hc₂, hcC₂, hb₂⟩ := (asympEquiv_iff_mul_bounds hk).mp hgk
  rw [asympEquiv_iff_mul_bounds hk]
  refine ⟨c₁ * c₂, C₁ * C₂, mul_pos hc₁ hc₂,
    mul_le_mul hcC₁ hcC₂ hc₂.le (hc₁.le.trans hcC₁), fun x ↦ ?_⟩
  constructor
  · calc
      c₁ * c₂ * k x = c₁ * (c₂ * k x) := mul_assoc _ _ _
      _ ≤ c₁ * g x := mul_le_mul_of_nonneg_left (hb₂ x).1 hc₁.le
      _ ≤ f x := (hb₁ x).1
  · calc
      f x ≤ C₁ * g x := (hb₁ x).2
      _ ≤ C₁ * (C₂ * k x) := mul_le_mul_of_nonneg_left (hb₂ x).2 (hc₁.le.trans hcC₁)
      _ = C₁ * C₂ * k x := (mul_assoc _ _ _).symm

/-- `AsympEquiv` is preserved under raising both sides to any real power $p \in \mathbb{R}$. -/
theorem rpow {N : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℝ} (h : AsympEquiv f g) (p : ℝ) :
    AsympEquiv (fun x ↦ (f x) ^ p) (fun x ↦ (g x) ^ p) := by
  rw [asympEquiv_iff] at h ⊢
  obtain ⟨hf, hg, c, C, hc, hcC, hb⟩ := h
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  refine ⟨fun x ↦ Real.rpow_pos_of_pos (hf x) p, fun x ↦ Real.rpow_pos_of_pos (hg x) p,
    min (c ^ p) (C ^ p), max (c ^ p) (C ^ p),
    lt_min (Real.rpow_pos_of_pos hc p) (Real.rpow_pos_of_pos hC p),
    (min_le_left _ _).trans (le_max_left _ _), fun x ↦ ?_⟩
  rw [← Real.div_rpow (hf x).le (hg x).le p]
  rcases le_total 0 p with hp | hp
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow hc.le (hb x).1 hp),
      (Real.rpow_le_rpow (div_nonneg (hf x).le (hg x).le) (hb x).2 hp).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (div_pos (hf x) (hg x))
        (hb x).2 hp),
      (Real.rpow_le_rpow_of_nonpos hc (hb x).1 hp).trans (le_max_left _ _)⟩

/-- Scaling the left side by a positive constant preserves `AsympEquiv`. -/
theorem const_mul {N : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℝ} {k : ℝ} (hk : 0 < k)
    (h : AsympEquiv f g) : AsympEquiv (fun x ↦ k * f x) g := by
  have hg := h.pos_right
  obtain ⟨c, C, hc, hcC, hb⟩ := (asympEquiv_iff_mul_bounds hg).mp h
  rw [asympEquiv_iff_mul_bounds hg]
  refine ⟨k * c, k * C, mul_pos hk hc, mul_le_mul_of_nonneg_left hcC hk.le, fun x ↦ ?_⟩
  exact ⟨by nlinarith [(hb x).1], by nlinarith [(hb x).2]⟩

/-- Pointwise multiplication preserves `AsympEquiv`. -/
theorem mul {N : ℕ} {f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (h₁ : AsympEquiv f₁ g₁) (h₂ : AsympEquiv f₂ g₂) :
    AsympEquiv (fun x ↦ f₁ x * f₂ x) (fun x ↦ g₁ x * g₂ x) := by
  have hg₁ := h₁.pos_right
  have hg₂ := h₂.pos_right
  obtain ⟨c₁, C₁, hc₁, hcC₁, hb₁⟩ := (asympEquiv_iff_mul_bounds hg₁).mp h₁
  obtain ⟨c₂, C₂, hc₂, hcC₂, hb₂⟩ := (asympEquiv_iff_mul_bounds hg₂).mp h₂
  rw [asympEquiv_iff_mul_bounds (fun x ↦ mul_pos (hg₁ x) (hg₂ x))]
  refine ⟨c₁ * c₂, C₁ * C₂, mul_pos hc₁ hc₂,
    mul_le_mul hcC₁ hcC₂ hc₂.le (hc₁.le.trans hcC₁), fun x ↦ ?_⟩
  constructor
  · calc
      c₁ * c₂ * (g₁ x * g₂ x) = (c₁ * g₁ x) * (c₂ * g₂ x) := by ring
      _ ≤ f₁ x * f₂ x :=
        mul_le_mul (hb₁ x).1 (hb₂ x).1 (mul_pos hc₂ (hg₂ x)).le (h₁.pos_left x).le
  · calc
      f₁ x * f₂ x ≤ (C₁ * g₁ x) * (C₂ * g₂ x) :=
        mul_le_mul (hb₁ x).2 (hb₂ x).2 (h₂.pos_left x).le
          (mul_nonneg (hc₁.le.trans hcC₁) (hg₁ x).le)
      _ = C₁ * C₂ * (g₁ x * g₂ x) := by ring

/-- Pointwise division preserves `AsympEquiv`. -/
theorem div {N : ℕ} {f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (h₁ : AsympEquiv f₁ g₁) (h₂ : AsympEquiv f₂ g₂) :
    AsympEquiv (fun x ↦ f₁ x / f₂ x) (fun x ↦ g₁ x / g₂ x) := by
  have hinv : AsympEquiv (fun x ↦ (f₂ x)⁻¹) (fun x ↦ (g₂ x)⁻¹) := by
    simpa [Real.rpow_neg_one] using h₂.rpow (-1)
  simpa [div_eq_mul_inv] using h₁.mul hinv

/-- Pointwise addition preserves `AsympEquiv`. -/
theorem add {N : ℕ} {f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (h₁ : AsympEquiv f₁ g₁) (h₂ : AsympEquiv f₂ g₂) :
    AsympEquiv (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) := by
  have hg₁ := h₁.pos_right
  have hg₂ := h₂.pos_right
  obtain ⟨c₁, C₁, hc₁, hcC₁, hb₁⟩ := (asympEquiv_iff_mul_bounds hg₁).mp h₁
  obtain ⟨c₂, C₂, hc₂, hcC₂, hb₂⟩ := (asympEquiv_iff_mul_bounds hg₂).mp h₂
  rw [asympEquiv_iff_mul_bounds (fun x ↦ add_pos (hg₁ x) (hg₂ x))]
  refine ⟨min c₁ c₂, max C₁ C₂, lt_min hc₁ hc₂,
    (min_le_left _ _).trans (hcC₁.trans (le_max_left _ _)), fun x ↦ ?_⟩
  constructor
  · calc
      min c₁ c₂ * (g₁ x + g₂ x) = min c₁ c₂ * g₁ x + min c₁ c₂ * g₂ x := mul_add _ _ _
      _ ≤ c₁ * g₁ x + c₂ * g₂ x := add_le_add
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (hg₁ x).le)
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (hg₂ x).le)
      _ ≤ f₁ x + f₂ x := add_le_add (hb₁ x).1 (hb₂ x).1
  · calc
      f₁ x + f₂ x ≤ C₁ * g₁ x + C₂ * g₂ x := add_le_add (hb₁ x).2 (hb₂ x).2
      _ ≤ max C₁ C₂ * g₁ x + max C₁ C₂ * g₂ x := add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg₁ x).le)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (hg₂ x).le)
      _ = max C₁ C₂ * (g₁ x + g₂ x) := (mul_add _ _ _).symm

end AsympEquiv

/-! ### 3. Local Hölder space $C^{0,\gamma}_{\mathrm{loc}}(\mathbb{R}^N)$ -/

/-- A function $f : \mathbb{R}^N \to \mathbb{R}$ belongs to the local Hölder space
$C^{0,\gamma}_{\mathrm{loc}}(\mathbb{R}^N)$ if it is $\gamma$-Hölder continuous on every closed
ball $\overline{B_R(0)}$ of positive radius $R > 0$. -/
def IsLocHolder {N : ℕ} (γ : ℝ≥0) (f : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ≥0, HolderOnWith C γ f (Metric.closedBall 0 R)

/-- Function-level unfolding of `IsLocHolder`. -/
theorem isLocHolder_def {N : ℕ} :
    IsLocHolder (N := N) = fun γ f ↦
      ∀ R : ℝ, 0 < R → ∃ C : ℝ≥0, HolderOnWith C γ f (Metric.closedBall 0 R) := by rfl

@[simp, grind =]
theorem isLocHolder_iff {N : ℕ} {γ : ℝ≥0} {f : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsLocHolder γ f ↔
      ∀ R : ℝ, 0 < R → ∃ C : ℝ≥0, HolderOnWith C γ f (Metric.closedBall 0 R) := by rfl

namespace IsLocHolder

/-- A locally $\gamma$-Hölder function is $\gamma$-Hölder on every closed ball
$\overline{B_R(x_0)}$ of positive radius around an arbitrary center $x_0 \in \mathbb{R}^N$. -/
theorem holderOnWith_closedBall_center {N : ℕ} {γ : ℝ≥0} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : IsLocHolder γ f) (x₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ≥0, HolderOnWith C γ f (Metric.closedBall x₀ R) := by
  obtain ⟨C, hC⟩ := hf (‖x₀‖ + R) (by positivity)
  refine ⟨C, hC.mono fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  calc
    ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
    _ ≤ R + ‖x₀‖ := by linarith [mem_closedBall.mp hx, dist_eq_norm x x₀]
    _ = ‖x₀‖ + R := add_comm _ _

/-- A locally $\gamma$-Hölder function is $\gamma$-Hölder on every open ball $B_R(x_0)$ of
positive radius around $x_0 \in \mathbb{R}^N$. -/
theorem holderOnWith_ball {N : ℕ} {γ : ℝ≥0} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : IsLocHolder γ f) (x₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ≥0, HolderOnWith C γ f (Metric.ball x₀ R) := by
  obtain ⟨C, hC⟩ := hf.holderOnWith_closedBall_center x₀ hR
  exact ⟨C, hC.mono Metric.ball_subset_closedBall⟩

/-- For $\gamma > 0$, every $f \in C^{0,\gamma}_{\mathrm{loc}}(\mathbb{R}^N)$ is continuous on
$\mathbb{R}^N$. -/
theorem continuous {N : ℕ} {γ : ℝ≥0} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hγ : 0 < γ) (hf : IsLocHolder γ f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨C, hC⟩ := hf (‖x‖ + 1) (by positivity)
  have hmem : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (‖x‖ + 1) ∈ 𝓝 x :=
    Metric.closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr (by linarith))
  exact (hC.continuousOn hγ).continuousAt hmem

/-- Monotonicity of local Hölder spaces in the exponent: if $\nu \le \gamma$, then
$C^{0,\gamma}_{\mathrm{loc}}(\mathbb{R}^N) \subseteq C^{0,\nu}_{\mathrm{loc}}(\mathbb{R}^N)$. -/
theorem mono_exponent {N : ℕ} {ν γ : ℝ≥0} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hνγ : ν ≤ γ) (hf : IsLocHolder γ f) : IsLocHolder ν f :=
  fun R hR ↦ HolderOnWith.exists_holderOnWith_of_le (hf R hR) hνγ Metric.isBounded_closedBall

/-- Any globally $\gamma$-Hölder function with explicit constant $C$ is locally $\gamma$-Hölder. -/
theorem of_holderWith {N : ℕ} {C γ : ℝ≥0} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : HolderWith C γ f) : IsLocHolder γ f :=
  fun R _ ↦ ⟨C, hf.holderOnWith (Metric.closedBall 0 R)⟩

/-- Any globally $\gamma$-Hölder function (`MemHolder γ f`) is locally $\gamma$-Hölder. -/
theorem of_memHolder {N : ℕ} {γ : ℝ≥0} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : MemHolder γ f) : IsLocHolder γ f :=
  let ⟨_, hC⟩ := hf
  of_holderWith hC

/-- Constant functions belong to $C^{0,\gamma}_{\mathrm{loc}}(\mathbb{R}^N)$. -/
theorem const {N : ℕ} (γ : ℝ≥0) (c : ℝ) : IsLocHolder (N := N) γ (fun _ ↦ c) :=
  of_holderWith (HolderWith.const (C := 0))

/-- Closure of $C^{0,\gamma}_{\mathrm{loc}}(\mathbb{R}^N)$ under pointwise addition. -/
theorem add {N : ℕ} {γ : ℝ≥0} {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : IsLocHolder γ f) (hg : IsLocHolder γ g) : IsLocHolder γ (fun x ↦ f x + g x) := by
  intro R hR
  obtain ⟨Cf, hCf⟩ := hf R hR
  obtain ⟨Cg, hCg⟩ := hg R hR
  refine ⟨Cf + Cg, ?_⟩
  rw [← HolderWith.restrict_iff] at hCf hCg ⊢
  exact hCf.add hCg

/-- Closure of $C^{0,\gamma}_{\mathrm{loc}}(\mathbb{R}^N)$ under multiplication by a scalar
constant. -/
theorem const_mul {N : ℕ} {γ : ℝ≥0} (c : ℝ) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : IsLocHolder γ f) : IsLocHolder γ (fun x ↦ c * f x) := by
  intro R hR
  obtain ⟨Cf, hCf⟩ := hf R hR
  refine ⟨Cf * ‖c‖₊, ?_⟩
  rw [← HolderWith.restrict_iff] at hCf ⊢
  exact hCf.smul c

/-- Closure of $C^{0,\gamma}_{\mathrm{loc}}(\mathbb{R}^N)$ under pointwise subtraction. -/
theorem sub {N : ℕ} {γ : ℝ≥0} {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : IsLocHolder γ f) (hg : IsLocHolder γ g) : IsLocHolder γ (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add (hg.const_mul (-1))

/-- Every function $\gamma$-Hölder on $\overline{B_R(0)}$ ($R > 0$) is uniformly bounded on
$\overline{B_R(0)}$. -/
private theorem exists_norm_le_on_closedBall {N : ℕ} {C γ : ℝ≥0} {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : HolderOnWith C γ f (Metric.closedBall 0 R)) :
    ∃ M : ℝ≥0, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R, ‖f x‖ ≤ M := by
  have h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ Metric.closedBall 0 R :=
    Metric.mem_closedBall_self hR.le
  refine ⟨C * R.toNNReal ^ (γ : ℝ) + ‖f 0‖₊, fun x hx ↦ ?_⟩
  have hdist : dist (f x) (f 0) ≤ (C : ℝ) * (R.toNNReal : ℝ) ^ (γ : ℝ) := by
    refine hf.dist_le_of_le hx h0 ?_
    rw [dist_zero_right, Real.coe_toNNReal R hR.le]
    exact mem_closedBall_zero_iff.mp hx
  calc
    ‖f x‖ = ‖(f x - f 0) + f 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖f x - f 0‖ + ‖f 0‖ := norm_add_le _ _
    _ = dist (f x) (f 0) + ‖f 0‖ := by rw [dist_eq_norm]
    _ ≤ (C : ℝ) * (R.toNNReal : ℝ) ^ (γ : ℝ) + ‖f 0‖ := by linarith
    _ = ↑(C * R.toNNReal ^ (γ : ℝ) + ‖f 0‖₊) := by push_cast; rfl

/-- Closure of $C^{0,\gamma}_{\mathrm{loc}}(\mathbb{R}^N)$ under pointwise multiplication. -/
theorem mul {N : ℕ} {γ : ℝ≥0} {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : IsLocHolder γ f) (hg : IsLocHolder γ g) : IsLocHolder γ (fun x ↦ f x * g x) := by
  intro R hR
  obtain ⟨Cf, hCf⟩ := hf R hR
  obtain ⟨Cg, hCg⟩ := hg R hR
  obtain ⟨Mf, hMf⟩ := exists_norm_le_on_closedBall hR hCf
  obtain ⟨Mg, hMg⟩ := exists_norm_le_on_closedBall hR hCg
  exact ⟨‖ContinuousLinearMap.mul ℝ ℝ‖₊ * (Mf * Cg + Mg * Cf),
    (ContinuousLinearMap.mul ℝ ℝ).holderOnWith_comp₂ hCf hCg hMf hMg⟩

/-- If $f \in C^{0,\gamma}_{\mathrm{loc}}(\mathbb{R}^N)$ with $\gamma > 0$ is everywhere strictly
positive, then $x \mapsto f(x)^q$ belongs to $C^{0,\gamma}_{\mathrm{loc}}(\mathbb{R}^N)$ for every
real exponent $q \in \mathbb{R}$. -/
theorem rpow_of_pos {N : ℕ} {γ : ℝ≥0} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hγ : 0 < γ) (hf : IsLocHolder γ f) (hf_pos : ∀ x, 0 < f x) (q : ℝ) :
    IsLocHolder γ (fun x ↦ (f x) ^ q) := by
  intro R hR
  set B : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 R
  have hB_comp : IsCompact B := isCompact_closedBall 0 R
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨Cf, hCf⟩ := hf R hR
  have hcontB : ContinuousOn f B := hCf.continuousOn hγ
  obtain ⟨xmin, _, hmin⟩ := hB_comp.exists_isMinOn hB_ne hcontB
  obtain ⟨xmax, _, hmax⟩ := hB_comp.exists_isMaxOn hB_ne hcontB
  set m : ℝ := f xmin
  set M : ℝ := f xmax
  have hm_pos : 0 < m := hf_pos xmin
  have hM_pos : 0 < M := hf_pos xmax
  have hmaps : MapsTo f B (Set.Icc m M) := fun x hx ↦ ⟨hmin hx, hmax hx⟩
  set K : ℝ≥0 := ⟨|q| * max (m ^ (q - 1)) (M ^ (q - 1)), by positivity⟩
  have hlip : LipschitzOnWith K (fun t : ℝ ↦ t ^ q) (Set.Icc m M) := by
    refine (convex_Icc m M).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht ↦ (Real.hasDerivAt_rpow_const (p := q)
        (Or.inl (lt_of_lt_of_le hm_pos ht.1).ne')).hasDerivWithinAt) fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le hm_pos ht.1
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_mul, abs_of_pos
      (Real.rpow_pos_of_pos ht_pos (q - 1))]
    change |q| * t ^ (q - 1) ≤ |q| * max (m ^ (q - 1)) (M ^ (q - 1))
    gcongr
    rcases le_total 0 (q - 1) with hq1 | hq1
    · exact (Real.rpow_le_rpow ht_pos.le ht.2 hq1).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hm_pos ht.1 hq1).trans (le_max_left _ _)
  have hcomp := hlip.holderOnWith.comp hCf hmaps
  rw [one_mul] at hcomp
  exact ⟨K * Cf ^ (1 : ℝ), hcomp⟩

/-- If $f, g \in C^{0,\gamma}_{\mathrm{loc}}(\mathbb{R}^N)$ with $\gamma > 0$ and $g > 0$
everywhere, then $f / g \in C^{0,\gamma}_{\mathrm{loc}}(\mathbb{R}^N)$. -/
theorem div_of_pos {N : ℕ} {γ : ℝ≥0} {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hγ : 0 < γ) (hf : IsLocHolder γ f) (hg : IsLocHolder γ g) (hg_pos : ∀ x, 0 < g x) :
    IsLocHolder γ (fun x ↦ f x / g x) := by
  have hinv : IsLocHolder γ (fun x ↦ (g x)⁻¹) := by
    simpa [Real.rpow_neg_one] using hg.rpow_of_pos hγ hg_pos (-1)
  simpa [div_eq_mul_inv] using hf.mul hinv

end IsLocHolder

/-! ### 4. Smooth profiles and decay weights -/

/-- The Japanese bracket $\phi(x) := (1 + \|x\|^2)^{1/2}$ on $\mathbb{R}^N$. -/
def phiBracket {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)

/-- Function-level unfolding of `phiBracket`. -/
theorem phiBracket_def {N : ℕ} :
    phiBracket (N := N) = fun x ↦ Real.sqrt (1 + ‖x‖ ^ 2) := by rfl

@[simp, grind =]
theorem phiBracket_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    phiBracket x = Real.sqrt (1 + ‖x‖ ^ 2) := by rfl

/-- The smooth comparison profile $\Psi_{a,b}(x) := \phi(x)^{-a} e^{-b \phi(x)}$ on
$\mathbb{R}^N$. -/
def psiProfile {N : ℕ} (a b : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (phiBracket x) ^ (-a) * Real.exp (-b * phiBracket x)

/-- Function-level unfolding of `psiProfile`. -/
theorem psiProfile_def {N : ℕ} :
    psiProfile (N := N) =
      fun a b x ↦ (phiBracket x) ^ (-a) * Real.exp (-b * phiBracket x) := by rfl

@[simp, grind =]
theorem psiProfile_apply {N : ℕ} (a b : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    psiProfile a b x = (phiBracket x) ^ (-a) * Real.exp (-b * phiBracket x) := by rfl

/-- The pure power comparison profile $\Phi_a(x) := (1 + \|x\|^2)^{-a/2}$ on $\mathbb{R}^N$. -/
def phiProfile {N : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (-a / 2)

/-- Function-level unfolding of `phiProfile`. -/
theorem phiProfile_def {N : ℕ} :
    phiProfile (N := N) = fun a x ↦ (1 + ‖x‖ ^ 2) ^ (-a / 2) := by rfl

@[simp, grind =]
theorem phiProfile_apply {N : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    phiProfile a x = (1 + ‖x‖ ^ 2) ^ (-a / 2) := by rfl

/-- The standard exponential-power weight $(1 + \|x\|)^{-a} e^{-b \|x\|}$ on $\mathbb{R}^N$. -/
def expPowerWeight {N : ℕ} (a b : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 + ‖x‖) ^ (-a) * Real.exp (-b * ‖x‖)

/-- Function-level unfolding of `expPowerWeight`. -/
theorem expPowerWeight_def {N : ℕ} :
    expPowerWeight (N := N) = fun a b x ↦ (1 + ‖x‖) ^ (-a) * Real.exp (-b * ‖x‖) := by rfl

@[simp, grind =]
theorem expPowerWeight_apply {N : ℕ} (a b : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    expPowerWeight a b x = (1 + ‖x‖) ^ (-a) * Real.exp (-b * ‖x‖) := by rfl

/-- The standard polynomial decay weight $(1 + \|x\|)^{-a}$ on $\mathbb{R}^N$. -/
def powerWeight {N : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 + ‖x‖) ^ (-a)

/-- Function-level unfolding of `powerWeight`. -/
theorem powerWeight_def {N : ℕ} :
    powerWeight (N := N) = fun a x ↦ (1 + ‖x‖) ^ (-a) := by rfl

@[simp, grind =]
theorem powerWeight_apply {N : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    powerWeight a x = (1 + ‖x‖) ^ (-a) := by rfl

/-- The power profile $\Phi_a$ coincides with $\Psi_{a,0}$. -/
theorem phiProfile_eq_psiProfile_zero {N : ℕ} (a : ℝ) :
    phiProfile (N := N) a = psiProfile a 0 := by
  ext x
  rw [phiProfile_apply, psiProfile_apply, phiBracket_apply, neg_zero, zero_mul, Real.exp_zero,
    mul_one, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  ring_nf

/-- The polynomial weight $(1 + \|x\|)^{-a}$ coincides with `expPowerWeight a 0`. -/
theorem powerWeight_eq_expPowerWeight_zero {N : ℕ} (a : ℝ) :
    powerWeight (N := N) a = expPowerWeight a 0 := by
  ext x
  simp

/-- The Japanese bracket satisfies $1 \le \phi(x)$ for all $x \in \mathbb{R}^N$. -/
theorem one_le_phiBracket {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : 1 ≤ phiBracket x := by
  rw [phiBracket_apply, Real.one_le_sqrt]
  nlinarith [sq_nonneg ‖x‖]

/-- The Japanese bracket is strictly positive everywhere on $\mathbb{R}^N$. -/
theorem phiBracket_pos {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : 0 < phiBracket x :=
  lt_of_lt_of_le zero_lt_one (one_le_phiBracket x)

/-- Squaring $\phi(x)$ recovers $1 + \|x\|^2$. -/
theorem phiBracket_sq {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    (phiBracket x) ^ 2 = 1 + ‖x‖ ^ 2 := by
  rw [phiBracket_apply, Real.sq_sqrt (by positivity)]

/-- The Euclidean norm is bounded above by $\phi(x)$. -/
theorem norm_le_phiBracket {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ‖x‖ ≤ phiBracket x := by
  rw [phiBracket_apply]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Upper bound $\phi(x) \le \|x\| + 1$. -/
theorem phiBracket_le_norm_add_one {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    phiBracket x ≤ ‖x‖ + 1 := by
  rw [phiBracket_apply, add_comm ‖x‖ 1]
  exact sqrt_one_add_norm_sq_le x

/-- Upper bound $\phi(x) \le 1 + \|x\|$. -/
theorem phiBracket_le_one_add_norm {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    phiBracket x ≤ 1 + ‖x‖ := by
  rw [phiBracket_apply]
  exact sqrt_one_add_norm_sq_le x

/-- Lower comparability $1 + \|x\| \le \sqrt{2}\, \phi(x)$. -/
theorem one_add_norm_le_sqrt_two_mul_phiBracket {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    1 + ‖x‖ ≤ Real.sqrt 2 * phiBracket x := by
  rw [phiBracket_apply]
  exact one_add_norm_le_sqrt_two_mul_sqrt x

/-- Strict positivity of `expPowerWeight a b x`. -/
theorem expPowerWeight_pos {N : ℕ} (a b : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    0 < expPowerWeight a b x := by
  rw [expPowerWeight_apply]
  positivity

/-- Strict positivity of `powerWeight a x`. -/
theorem powerWeight_pos {N : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    0 < powerWeight a x := by
  rw [powerWeight_apply]
  positivity

/-- Strict positivity of `psiProfile a b x`. -/
theorem psiProfile_pos {N : ℕ} (a b : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    0 < psiProfile a b x := by
  rw [psiProfile_apply]
  have hφ := phiBracket_pos x
  positivity

/-- Strict positivity of `phiProfile a x`. -/
theorem phiProfile_pos {N : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    0 < phiProfile a x := by
  rw [phiProfile_apply]
  positivity

/-- For $a, b \ge 0$, the profile $\Psi_{a,b}$ is bounded above by $1$ on $\mathbb{R}^N$. -/
theorem psiProfile_le_one {N : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x : EuclideanSpace ℝ (Fin N)) : psiProfile a b x ≤ 1 := by
  rw [psiProfile_apply]
  have h1 : (phiBracket x) ^ (-a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_phiBracket x) (by linarith)
  have h2 : Real.exp (-b * phiBracket x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [phiBracket_pos x])
  exact (mul_le_mul h1 h2 (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Antitonicity of $\Psi_{a,b}$ in both decay parameters: if $a_1 \le a_2$ and $b_1 \le b_2$, then
$\Psi_{a_2,b_2}(x) \le \Psi_{a_1,b_1}(x)$. -/
theorem psiProfile_anti {N : ℕ} {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (x : EuclideanSpace ℝ (Fin N)) : psiProfile a₂ b₂ x ≤ psiProfile a₁ b₁ x := by
  rw [psiProfile_apply, psiProfile_apply]
  refine mul_le_mul ?_ ?_ (Real.exp_nonneg _)
    (Real.rpow_nonneg (phiBracket_pos x).le _)
  · exact Real.rpow_le_rpow_of_exponent_le (one_le_phiBracket x) (by linarith)
  · exact Real.exp_le_exp.mpr (by nlinarith [phiBracket_pos x])

/-- Power law $\Psi_{a,b}(x)^p = \Psi_{ap, bp}(x)$ for all $a, b, p \in \mathbb{R}$. -/
theorem psiProfile_rpow {N : ℕ} (a b p : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    (psiProfile a b x) ^ p = psiProfile (a * p) (b * p) x := by
  rw [psiProfile_apply, psiProfile_apply,
    Real.mul_rpow (Real.rpow_nonneg (phiBracket_pos x).le _) (Real.exp_nonneg _),
    ← Real.rpow_mul (phiBracket_pos x).le, ← Real.exp_mul]
  congr 2 <;> ring

/-- Product law $\Psi_{a_1,b_1}(x) \Psi_{a_2,b_2}(x) = \Psi_{a_1+a_2, b_1+b_2}(x)$. -/
theorem psiProfile_mul {N : ℕ} (a₁ b₁ a₂ b₂ : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    psiProfile a₁ b₁ x * psiProfile a₂ b₂ x = psiProfile (a₁ + a₂) (b₁ + b₂) x := by
  have h1 : -a₁ + -a₂ = -(a₁ + a₂) := by ring
  have h2 : -b₁ * phiBracket x + -b₂ * phiBracket x = -(b₁ + b₂) * phiBracket x := by ring
  rw [psiProfile_apply, psiProfile_apply, psiProfile_apply, mul_mul_mul_comm,
    ← Real.rpow_add (phiBracket_pos x), ← Real.exp_add, h1, h2]

/-- Quotient law $\Psi_{a_1,b_1}(x) / \Psi_{a_2,b_2}(x) = \Psi_{a_1-a_2, b_1-b_2}(x)$. -/
theorem psiProfile_div {N : ℕ} (a₁ b₁ a₂ b₂ : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    psiProfile a₁ b₁ x / psiProfile a₂ b₂ x = psiProfile (a₁ - a₂) (b₁ - b₂) x := by
  have h1 : -a₁ - -a₂ = -(a₁ - a₂) := by ring
  have h2 : -b₁ * phiBracket x - -b₂ * phiBracket x = -(b₁ - b₂) * phiBracket x := by ring
  rw [psiProfile_apply, psiProfile_apply, psiProfile_apply, ← div_mul_div_comm,
    ← Real.rpow_sub (phiBracket_pos x), ← Real.exp_sub, h1, h2]

/-- Smoothness (`ContDiff ℝ ⊤`) of the Japanese bracket $\phi$. -/
theorem contDiff_phiBracket {N : ℕ} : ContDiff ℝ ⊤ (phiBracket (N := N)) := by
  have hfun : (phiBracket : EuclideanSpace ℝ (Fin N) → ℝ) =
      fun x ↦ (1 + ‖x‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    ext x
    rw [phiBracket_apply, Real.sqrt_eq_rpow]
  rw [hfun]
  exact contDiff_iff_contDiffAt.mpr fun x ↦
    ((contDiff_const.add (contDiff_norm_sq ℝ)).contDiffAt).rpow_const_of_ne (by positivity)

/-- Smoothness (`ContDiff ℝ ⊤`) of the comparison profile $\Psi_{a,b}$. -/
theorem contDiff_psiProfile {N : ℕ} (a b : ℝ) : ContDiff ℝ ⊤ (psiProfile (N := N) a b) := by
  have hrpow : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin N) ↦ (phiBracket x) ^ (-a)) :=
    contDiff_iff_contDiffAt.mpr fun x ↦
      contDiff_phiBracket.contDiffAt.rpow_const_of_ne (phiBracket_pos x).ne'
  have hexp : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-b * phiBracket x)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_phiBracket)
  exact hrpow.mul hexp

/-- Smoothness (`ContDiff ℝ ⊤`) of the power profile $\Phi_a$. -/
theorem contDiff_phiProfile {N : ℕ} (a : ℝ) : ContDiff ℝ ⊤ (phiProfile (N := N) a) := by
  rw [phiProfile_eq_psiProfile_zero]
  exact contDiff_psiProfile a 0

/-- A differentiable function uniformly bounded by $M$ with Fréchet derivative uniformly bounded
by $M$ is globally $\gamma$-Hölder with constant $2 M$ for every $\gamma \le 1$. -/
private theorem holderWith_two_mul_of_norm_le_of_norm_fderiv_le {N : ℕ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {M γ : ℝ≥0} (hγ : γ ≤ 1) (hg : Differentiable ℝ g)
    (hg0 : ∀ x, ‖g x‖ ≤ M) (hg1 : ∀ x, ‖fderiv ℝ g x‖ ≤ M) :
    HolderWith (2 * M) γ g := by
  have hlip : LipschitzWith M g := lipschitzWith_of_nnNorm_fderiv_le hg fun x ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact hg1 x
  intro x y
  have hdist : dist (g x) (g y) ≤ ((2 * M : ℝ≥0) : ℝ) * dist x y ^ (γ : ℝ) := by
    rcases le_or_gt (dist x y) 1 with hxy | hxy
    · rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
      · have hgx : dist (g x) (g y) ≤ (M : ℝ) * dist x y := hlip.dist_le_mul x y
        rw [← hd0, mul_zero] at hgx
        exact hgx.trans (by positivity)
      · calc
          dist (g x) (g y) ≤ (M : ℝ) * dist x y := hlip.dist_le_mul x y
          _ ≤ (M : ℝ) * dist x y ^ (γ : ℝ) := by
            gcongr
            simpa using Real.rpow_le_rpow_of_exponent_ge hdpos hxy (NNReal.coe_le_coe.mpr hγ)
          _ ≤ ((2 * M : ℝ≥0) : ℝ) * dist x y ^ (γ : ℝ) := by
            push_cast
            gcongr
            linarith [M.coe_nonneg]
    · calc
        dist (g x) (g y) ≤ ‖g x‖ + ‖g y‖ := dist_le_norm_add_norm (g x) (g y)
        _ ≤ (M : ℝ) + M := add_le_add (hg0 x) (hg0 y)
        _ = ((2 * M : ℝ≥0) : ℝ) * 1 := by push_cast; ring
        _ ≤ ((2 * M : ℝ≥0) : ℝ) * dist x y ^ (γ : ℝ) := by
          gcongr
          exact Real.one_le_rpow hxy.le γ.coe_nonneg
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg γ.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hdist

/-- For $a, b \ge 0$ and $\gamma \le 1$, the smooth profile $\Psi_{a,b}$ is globally
$\gamma$-Hölder continuous on $\mathbb{R}^N$. -/
theorem memHolder_psiProfile {N : ℕ} {a b : ℝ} {γ : ℝ≥0} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hγ : γ ≤ 1) : MemHolder γ (psiProfile (N := N) a b) := by
  set K : ℝ≥0 := ⟨a + b, add_nonneg ha hb⟩
  set M : ℝ≥0 := max 1 K
  refine ⟨2 * M, holderWith_two_mul_of_norm_le_of_norm_fderiv_le hγ
    ((contDiff_psiProfile a b).differentiable (by simp)) (fun x ↦ ?_) (fun x ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (psiProfile_pos a b x).le]
    exact (psiProfile_le_one ha hb x).trans (by exact_mod_cast le_max_left 1 K)
  · have hφ_fderiv : HasFDerivAt (phiBracket (N := N))
        ((1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ) • innerSL ℝ x) x := by
      have hnorm_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2)
          ((2 : ℝ) • innerSL ℝ x) x := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        have heq : (fun h : EuclideanSpace ℝ (Fin N) ↦
            ‖x + h‖ ^ 2 - ‖x‖ ^ 2 - ((2 : ℝ) • innerSL ℝ x) h) = fun h ↦ ‖h‖ ^ 2 := by
          ext h
          rw [norm_add_sq_real]
          simp [smul_apply]
          ring
        rw [heq, Asymptotics.isLittleO_iff]
        intro c hc
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin N)) hc] with h hh
        rw [mem_ball_zero_iff] at hh
        rw [Real.norm_of_nonneg (sq_nonneg ‖h‖), sq]
        exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
      have h1add : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ 1 + ‖y‖ ^ 2)
          ((2 : ℝ) • innerSL ℝ x) x :=
        hnorm_sq.const_add 1
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (1 / 2 : ℝ))
          ((1 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ ((1 / 2 : ℝ) - 1)) (1 + ‖x‖ ^ 2) := by
        simpa using Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (x := 1 + ‖x‖ ^ 2)
          (Or.inl (by positivity))
      have hcomp := hpow.comp_hasFDerivAt x h1add
      have hfun :
          ((fun s : ℝ ↦ s ^ (1 / 2 : ℝ)) ∘ fun y : EuclideanSpace ℝ (Fin N) ↦ 1 + ‖y‖ ^ 2) =
            phiBracket :=
        funext fun y ↦ by rw [Function.comp_apply, phiBracket_apply, Real.sqrt_eq_rpow]
      have hderiv_eq :
          ((1 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ ((1 / 2 : ℝ) - 1)) • ((2 : ℝ) • innerSL ℝ x) =
            (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ) • innerSL ℝ x := by
        rw [smul_smul]
        congr 1
        rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
        ring
      rwa [hfun, hderiv_eq] at hcomp
    set t : ℝ := phiBracket x
    have ht1 : 1 ≤ t := one_le_phiBracket x
    have ht_pos : 0 < t := phiBracket_pos x
    set g' : ℝ := (-a * t ^ (-a - 1)) * Real.exp (-b * t) +
      t ^ (-a) * (Real.exp (-b * t) * (-b * 1))
    have hg_deriv : HasDerivAt (fun s : ℝ ↦ s ^ (-a) * Real.exp (-b * s)) g' t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (-a)) (-a * t ^ (-a - 1)) t := by
        simpa using Real.hasDerivAt_rpow_const (x := t) (p := -a) (Or.inl ht_pos.ne')
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-b * s))
          (Real.exp (-b * t) * (-b * 1)) t := ((hasDerivAt_id t).const_mul (-b)).exp
      exact h1.mul h2
    have hcomp_raw := hg_deriv.comp_hasFDerivAt x hφ_fderiv
    have hpsi_comp : ((fun s : ℝ ↦ s ^ (-a) * Real.exp (-b * s)) ∘ phiBracket) =
        psiProfile (N := N) a b := rfl
    rw [hpsi_comp] at hcomp_raw
    rw [hcomp_raw.fderiv, norm_smul, norm_smul, innerSL_apply_norm]
    have hφ_inv : ‖(1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)‖ * ‖x‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (by positivity),
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
        ← Real.sqrt_eq_rpow, ← phiBracket_apply, inv_mul_le_iff₀ ht_pos, mul_one]
      exact norm_le_phiBracket x
    have hpsi_val : t ^ (-a) * Real.exp (-b * t) = psiProfile a b x := rfl
    have hscal_eq : g' = -(a * t⁻¹ + b) * psiProfile a b x := by
      dsimp only [g']
      rw [← hpsi_val, Real.rpow_sub ht_pos, Real.rpow_one, div_eq_mul_inv]
      ring
    have hscal_le : ‖g'‖ ≤ a + b := by
      rw [hscal_eq, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (by positivity), abs_of_pos (psiProfile_pos a b x)]
      have ht_inv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
      calc
        (a * t⁻¹ + b) * psiProfile a b x ≤ (a * 1 + b) * 1 :=
          mul_le_mul (by nlinarith) (psiProfile_le_one ha hb x) (psiProfile_pos a b x).le
            (by positivity)
        _ = a + b := by ring
    calc
      ‖g'‖ * (‖(1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)‖ * ‖x‖)
        ≤ (a + b) * 1 := mul_le_mul hscal_le hφ_inv (by positivity) (by positivity)
      _ = a + b := mul_one _
      _ = (K : ℝ) := rfl
      _ ≤ M := by exact_mod_cast le_max_right 1 K

/-- For $a \ge 0$ and $\gamma \le 1$, the power profile $\Phi_a$ is globally $\gamma$-Hölder
continuous on $\mathbb{R}^N$. -/
theorem memHolder_phiProfile {N : ℕ} {a : ℝ} {γ : ℝ≥0} (ha : 0 ≤ a) (hγ : γ ≤ 1) :
    MemHolder γ (phiProfile (N := N) a) := by
  rw [phiProfile_eq_psiProfile_zero]
  exact memHolder_psiProfile ha le_rfl hγ

/-- Global asymptotic equivalence $\Psi_{a,b}(x) \simeq (1 + \|x\|)^{-a} e^{-b \|x\|}$ for all
$a, b \ge 0$. -/
theorem asympEquiv_psiProfile_expPowerWeight {N : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    AsympEquiv (psiProfile (N := N) a b) (expPowerWeight a b) := by
  rw [asympEquiv_iff_mul_bounds (expPowerWeight_pos a b)]
  have hc1 : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1C : 1 ≤ (Real.sqrt 2) ^ a :=
    Real.one_le_rpow (Real.le_sqrt_of_sq_le (by norm_num)) ha
  refine ⟨Real.exp (-b), (Real.sqrt 2) ^ a, Real.exp_pos _, hc1.trans h1C, fun x ↦ ?_⟩
  rw [psiProfile_apply, expPowerWeight_apply]
  constructor
  · have hp : (1 + ‖x‖) ^ (-a) ≤ (phiBracket x) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (phiBracket_pos x) (phiBracket_le_one_add_norm x) (by linarith)
    have he : Real.exp (-b) * Real.exp (-b * ‖x‖) ≤ Real.exp (-b * phiBracket x) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [phiBracket_le_one_add_norm x])
    calc
      Real.exp (-b) * ((1 + ‖x‖) ^ (-a) * Real.exp (-b * ‖x‖))
        = (1 + ‖x‖) ^ (-a) * (Real.exp (-b) * Real.exp (-b * ‖x‖)) := by ring
      _ ≤ (phiBracket x) ^ (-a) * Real.exp (-b * phiBracket x) :=
        mul_le_mul hp he (by positivity) (Real.rpow_nonneg (phiBracket_pos x).le _)
  · have hp : (phiBracket x) ^ (-a) ≤ (Real.sqrt 2) ^ a * (1 + ‖x‖) ^ (-a) := by
      have hle : (Real.sqrt 2 * phiBracket x) ^ (-a) ≤ (1 + ‖x‖) ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (one_add_norm_le_sqrt_two_mul_phiBracket x)
          (by linarith)
      rw [Real.mul_rpow (by positivity) (phiBracket_pos x).le,
        Real.rpow_neg (by positivity)] at hle
      exact (inv_mul_le_iff₀ (by positivity)).mp hle
    have he : Real.exp (-b * phiBracket x) ≤ Real.exp (-b * ‖x‖) :=
      Real.exp_le_exp.mpr (by nlinarith [norm_le_phiBracket x])
    calc
      (phiBracket x) ^ (-a) * Real.exp (-b * phiBracket x)
        ≤ ((Real.sqrt 2) ^ a * (1 + ‖x‖) ^ (-a)) * Real.exp (-b * ‖x‖) :=
          mul_le_mul hp he (Real.exp_nonneg _) (by positivity)
      _ = (Real.sqrt 2) ^ a * ((1 + ‖x‖) ^ (-a) * Real.exp (-b * ‖x‖)) := by ring

/-- Global asymptotic equivalence $\Phi_a(x) \simeq (1 + \|x\|)^{-a}$ for $a \ge 0$. -/
theorem asympEquiv_phiProfile_powerWeight {N : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    AsympEquiv (phiProfile (N := N) a) (powerWeight a) := by
  rw [phiProfile_eq_psiProfile_zero, powerWeight_eq_expPowerWeight_zero]
  exact asympEquiv_psiProfile_expPowerWeight ha le_rfl

/-- Whenever $a, b \ge 0$ and $a + b > 0$, the profile $\Psi_{a,b}(x)$ vanishes as
$\|x\| \to \infty$ (along `Filter.cocompact`). -/
theorem tendsto_psiProfile_cocompact_zero {N : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) :
    Filter.Tendsto (psiProfile (N := N) a b)
      (Filter.cocompact (EuclideanSpace ℝ (Fin N))) (nhds 0) := by
  have hφ_top : Tendsto (phiBracket (N := N)) (cocompact _) atTop :=
    tendsto_atTop_mono norm_le_phiBracket tendsto_norm_cocompact_atTop
  rcases lt_or_eq_of_le ha with ha_pos | rfl
  · refine squeeze_zero (fun x ↦ (psiProfile_pos a b x).le)
      (fun x ↦ psiProfile_anti le_rfl hb x) ?_
    have hfun : (psiProfile (N := N) a 0) = (fun t : ℝ ↦ t ^ (-a)) ∘ phiBracket := by
      ext x
      simp [psiProfile_apply]
    rw [hfun]
    exact (tendsto_rpow_neg_atTop ha_pos).comp hφ_top
  · have hb_pos : 0 < b := by linarith
    refine squeeze_zero (fun x ↦ (psiProfile_pos 0 b x).le) (fun _ ↦ le_rfl) ?_
    have hfun : (psiProfile (N := N) 0 b) = (fun t : ℝ ↦ Real.exp (-b * t)) ∘ phiBracket := by
      ext x
      simp [psiProfile_apply]
    rw [hfun]
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-b * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hb_pos))
    exact hexp.comp hφ_top

/-- Whenever $a > 0$, the power profile $\Phi_a(x)$ vanishes as $\|x\| \to \infty$ (along
`Filter.cocompact`). -/
theorem tendsto_phiProfile_cocompact_zero {N : ℕ} {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (phiProfile (N := N) a)
      (Filter.cocompact (EuclideanSpace ℝ (Fin N))) (nhds 0) := by
  rw [phiProfile_eq_psiProfile_zero]
  exact tendsto_psiProfile_cocompact_zero ha.le le_rfl (by linarith)

/-- When $a \ge 0$ and $b > 0$, the profile $\Psi_{a,b}$ is integrable on $\mathbb{R}^N$. -/
theorem integrable_psiProfile_of_pos_exp {N : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    MeasureTheory.Integrable (psiProfile (N := N) a b) MeasureTheory.volume := by
  set C : ℝ := ((N + 1).factorial : ℝ) / b ^ (N + 1)
  have hdom : Integrable
      (fun x : EuclideanSpace ℝ (Fin N) ↦ C * (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) + 1) / 2)) volume :=
    (integrable_rpow_neg_one_add_norm_sq
      (by rw [finrank_euclideanSpace_fin]; linarith)).const_mul C
  refine hdom.mono' (contDiff_psiProfile a b).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (psiProfile_pos a b x).le]
  have hfact := Real.pow_div_factorial_le_exp (b * phiBracket x)
    (mul_nonneg hb.le (phiBracket_pos x).le) (N + 1)
  have hpos_pow : 0 < (b * phiBracket x) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
    have hφ := phiBracket_pos x
    positivity
  have hexp_le : Real.exp (-b * phiBracket x) ≤ C * (phiBracket x) ^ (-((N : ℝ) + 1)) := by
    rw [neg_mul, Real.exp_neg]
    have hinv : (Real.exp (b * phiBracket x))⁻¹ ≤
        ((b * phiBracket x) ^ (N + 1) / ((N + 1).factorial : ℝ))⁻¹ :=
      inv_anti₀ hpos_pow hfact
    refine hinv.trans_eq ?_
    rw [inv_div, mul_pow, div_mul_eq_div_div,
      show -((N : ℝ) + 1) = -(((N + 1 : ℕ) : ℝ)) by push_cast; ring,
      Real.rpow_neg (phiBracket_pos x).le, Real.rpow_natCast, div_eq_mul_inv]
  have hbracket_pow :
      (phiBracket x) ^ (-((N : ℝ) + 1)) = (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) + 1) / 2) := by
    rw [phiBracket_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    ring_nf
  calc
    psiProfile a b x ≤ psiProfile 0 b x := psiProfile_anti ha le_rfl x
    _ = Real.exp (-b * phiBracket x) := by simp [psiProfile_apply]
    _ ≤ C * (phiBracket x) ^ (-((N : ℝ) + 1)) := hexp_le
    _ = C * (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) + 1) / 2) := by rw [hbracket_pow]

/-- When $a \ge 0$, $b > 0$, and $1 \le r < \infty$, the profile $\Psi_{a,b}$ belongs to
$L^r(\mathbb{R}^N)$. -/
theorem memLp_psiProfile_of_pos_exp {N : ℕ} {a b : ℝ} {r : ℝ≥0∞} (ha : 0 ≤ a) (hb : 0 < b)
    (hr1 : 1 ≤ r) (hrtop : r ≠ ⊤) :
    MeasureTheory.MemLp (psiProfile (N := N) a b) r MeasureTheory.volume := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  rw [← integrable_norm_rpow_iff (contDiff_psiProfile a b).continuous.aestronglyMeasurable
    hr0 hrtop]
  refine (integrable_psiProfile_of_pos_exp (mul_nonneg ha hr_pos.le)
    (mul_pos hb hr_pos)).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (psiProfile_pos a b x).le, psiProfile_rpow]

/-- Whenever $r > 0$ and $a r > N$, the power profile $\Phi_a$ belongs to $L^r(\mathbb{R}^N)$. -/
theorem memLp_phiProfile_ofReal {N : ℕ} {a r : ℝ} (hr : 0 < r) (har : (N : ℝ) < a * r) :
    MeasureTheory.MemLp (phiProfile (N := N) a) (ENNReal.ofReal r) MeasureTheory.volume := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  rw [← integrable_norm_rpow_iff (contDiff_phiProfile a).continuous.aestronglyMeasurable
    hr0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      (1 + ‖x‖ ^ 2) ^ (-(a * r) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (by rwa [finrank_euclideanSpace_fin])
  refine hint.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (phiProfile_pos a x).le, phiProfile_apply,
    ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-! ### 5. Non-local convolution operator, benchmark kernels, and kernel decay conditions -/

/-- The non-local convolution $(J * f)(x) := \int_{\mathbb{R}^N} J(x - z) f(z)\, dz$ on
$\mathbb{R}^N$. -/
def kernelConv {N : ℕ} (J f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ z, J (x - z) * f z

/-- Function-level unfolding of `kernelConv`. -/
theorem kernelConv_def {N : ℕ} :
    kernelConv (N := N) = fun J f x ↦ ∫ z, J (x - z) * f z := by rfl

@[simp, grind =]
theorem kernelConv_apply {N : ℕ} (J f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    kernelConv J f x = ∫ z, J (x - z) * f z := by rfl

/-- The benchmark exponential-power kernel $J(y) := (1 + \|y\|)^{-\alpha} e^{-\beta \|y\|}$. -/
def expPowerKernel {N : ℕ} (α β : ℝ) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 + ‖y‖) ^ (-α) * Real.exp (-β * ‖y‖)

/-- Function-level unfolding of `expPowerKernel`. -/
theorem expPowerKernel_def {N : ℕ} :
    expPowerKernel (N := N) = fun α β y ↦ (1 + ‖y‖) ^ (-α) * Real.exp (-β * ‖y‖) := by rfl

@[simp, grind =]
theorem expPowerKernel_apply {N : ℕ} (α β : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    expPowerKernel α β y = (1 + ‖y‖) ^ (-α) * Real.exp (-β * ‖y‖) := by rfl

/-- The benchmark polynomial-decay kernel $J(y) := (1 + \|y\|)^{-\alpha}$. -/
def powerKernel {N : ℕ} (α : ℝ) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 + ‖y‖) ^ (-α)

/-- Function-level unfolding of `powerKernel`. -/
theorem powerKernel_def {N : ℕ} :
    powerKernel (N := N) = fun α y ↦ (1 + ‖y‖) ^ (-α) := by rfl

@[simp, grind =]
theorem powerKernel_apply {N : ℕ} (α : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    powerKernel α y = (1 + ‖y‖) ^ (-α) := by rfl

/-- The singular Riesz potential kernel $J(y) := \|y\|^{\theta - N}$ on $\mathbb{R}^N$. -/
def rieszKernel (N : ℕ) (θ : ℝ) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖y‖ ^ (θ - (N : ℝ))

/-- Function-level unfolding of `rieszKernel`. -/
theorem rieszKernel_def (N : ℕ) :
    rieszKernel N = fun θ y ↦ ‖y‖ ^ (θ - (N : ℝ)) := by rfl

@[simp, grind =]
theorem rieszKernel_apply (N : ℕ) (θ : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    rieszKernel N θ y = ‖y‖ ^ (θ - (N : ℝ)) := by rfl

/-- Admissibility condition on the convolution kernel $J$ with Riesz exponent $\theta \in (0, N)$:
$J \in C^1(\mathbb{R}^N \setminus \{0\})$ is strictly positive away from the origin and satisfies
$J(z) \le c \|z\|^{\theta - N}$ and $\|\nabla J(z)\| \le c \|z\|^{\theta - N - 1}$ for all
$z \ne 0$. -/
def IsAdmissibleKernel {N : ℕ} (θ : ℝ) (J : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  0 < θ ∧ θ < (N : ℝ) ∧
    ContDiffOn ℝ 1 J ({0} : Set (EuclideanSpace ℝ (Fin N)))ᶜ ∧
    (∀ z ≠ 0, 0 < J z) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ z ≠ 0,
      J z ≤ c * ‖z‖ ^ (θ - (N : ℝ)) ∧ ‖gradient J z‖ ≤ c * ‖z‖ ^ (θ - (N : ℝ) - 1)

/-- Function-level unfolding of `IsAdmissibleKernel`. -/
theorem isAdmissibleKernel_def {N : ℕ} :
    IsAdmissibleKernel (N := N) = fun θ J ↦
      0 < θ ∧ θ < (N : ℝ) ∧
        ContDiffOn ℝ 1 J ({0} : Set (EuclideanSpace ℝ (Fin N)))ᶜ ∧
        (∀ z ≠ 0, 0 < J z) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ z ≠ 0,
          J z ≤ c * ‖z‖ ^ (θ - (N : ℝ)) ∧
            ‖gradient J z‖ ≤ c * ‖z‖ ^ (θ - (N : ℝ) - 1) := by rfl

@[simp, grind =]
theorem isAdmissibleKernel_iff {N : ℕ} {θ : ℝ} {J : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsAdmissibleKernel θ J ↔
      0 < θ ∧ θ < (N : ℝ) ∧
        ContDiffOn ℝ 1 J ({0} : Set (EuclideanSpace ℝ (Fin N)))ᶜ ∧
        (∀ z ≠ 0, 0 < J z) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ z ≠ 0,
          J z ≤ c * ‖z‖ ^ (θ - (N : ℝ)) ∧
            ‖gradient J z‖ ≤ c * ‖z‖ ^ (θ - (N : ℝ) - 1) := by rfl

/-- Exponential kernel decay condition $(E)$ with threshold $M_J > 0$: for every $0 < b < M_J$,
there exists $C > 0$ such that $y \mapsto J(x - y) e^{-b \|y\|}$ is integrable and its integral is
at most $C e^{-b \|x\|}$ for all $x \in \mathbb{R}^N$. -/
def HasExpKernelDecay {N : ℕ} (J : EuclideanSpace ℝ (Fin N) → ℝ) (M_J : ℝ) : Prop :=
  0 < M_J ∧ ∀ b : ℝ, 0 < b → b < M_J →
    ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin N),
      MeasureTheory.Integrable (fun y ↦ J (x - y) * Real.exp (-b * ‖y‖)) MeasureTheory.volume ∧
      ∫ y, J (x - y) * Real.exp (-b * ‖y‖) ≤ C * Real.exp (-b * ‖x‖)

/-- Function-level unfolding of `HasExpKernelDecay`. -/
theorem hasExpKernelDecay_def {N : ℕ} :
    HasExpKernelDecay (N := N) = fun J M_J ↦
      0 < M_J ∧ ∀ b : ℝ, 0 < b → b < M_J →
        ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin N),
          MeasureTheory.Integrable (fun y ↦ J (x - y) * Real.exp (-b * ‖y‖))
            MeasureTheory.volume ∧
          ∫ y, J (x - y) * Real.exp (-b * ‖y‖) ≤ C * Real.exp (-b * ‖x‖) := by rfl

@[simp, grind =]
theorem hasExpKernelDecay_iff {N : ℕ} {J : EuclideanSpace ℝ (Fin N) → ℝ} {M_J : ℝ} :
    HasExpKernelDecay J M_J ↔
      0 < M_J ∧ ∀ b : ℝ, 0 < b → b < M_J →
        ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin N),
          MeasureTheory.Integrable (fun y ↦ J (x - y) * Real.exp (-b * ‖y‖))
            MeasureTheory.volume ∧
          ∫ y, J (x - y) * Real.exp (-b * ‖y‖) ≤ C * Real.exp (-b * ‖x‖) := by rfl

/-- Power kernel decay condition $(P)$: for every $0 < b < N$, there exists $C > 0$ such that
$y \mapsto J(x - y) \|y\|^{-b}$ is integrable and its integral is at most $C (1 + \|x\|)^{-b}$ for
all $x \in \mathbb{R}^N$. -/
def HasPowerKernelDecay {N : ℕ} (J : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → b < (N : ℝ) →
    ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin N),
      MeasureTheory.Integrable (fun y ↦ J (x - y) * ‖y‖ ^ (-b)) MeasureTheory.volume ∧
      ∫ y, J (x - y) * ‖y‖ ^ (-b) ≤ C * (1 + ‖x‖) ^ (-b)

/-- Function-level unfolding of `HasPowerKernelDecay`. -/
theorem hasPowerKernelDecay_def {N : ℕ} :
    HasPowerKernelDecay (N := N) = fun J ↦
      ∀ b : ℝ, 0 < b → b < (N : ℝ) →
        ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin N),
          MeasureTheory.Integrable (fun y ↦ J (x - y) * ‖y‖ ^ (-b)) MeasureTheory.volume ∧
          ∫ y, J (x - y) * ‖y‖ ^ (-b) ≤ C * (1 + ‖x‖) ^ (-b) := by rfl

@[simp, grind =]
theorem hasPowerKernelDecay_iff {N : ℕ} {J : EuclideanSpace ℝ (Fin N) → ℝ} :
    HasPowerKernelDecay J ↔
      ∀ b : ℝ, 0 < b → b < (N : ℝ) →
        ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin N),
          MeasureTheory.Integrable (fun y ↦ J (x - y) * ‖y‖ ^ (-b)) MeasureTheory.volume ∧
          ∫ y, J (x - y) * ‖y‖ ^ (-b) ≤ C * (1 + ‖x‖) ^ (-b) := by rfl

/-- For $N \ge 1$, any function $C^1$ on $\mathbb{R}^N \setminus \{0\}$ is almost everywhere
strongly measurable with respect to Lebesgue measure on $\mathbb{R}^N$. -/
theorem aestronglyMeasurable_of_contDiffOn_compl_zero {N : ℕ} (hN : 1 ≤ N)
    {J : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : ContDiffOn ℝ 1 J ({0} : Set (EuclideanSpace ℝ (Fin N)))ᶜ) :
    MeasureTheory.AEStronglyMeasurable J MeasureTheory.volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hmeas : AEStronglyMeasurable J (volume.restrict ({0} : Set (EuclideanSpace ℝ (Fin N)))ᶜ) :=
    hJ.continuousOn.aestronglyMeasurable isClosed_singleton.isOpen_compl.measurableSet
  rwa [restrict_compl_singleton] at hmeas

/-- Any admissible kernel forces $N \ge 1$ (since $0 < \theta < N$). -/
theorem IsAdmissibleKernel.one_le_dim {N : ℕ} {θ : ℝ} {J : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : IsAdmissibleKernel θ J) : 1 ≤ N := by
  rw [isAdmissibleKernel_iff] at hJ
  have hpos : (0 : ℝ) < (N : ℝ) := hJ.1.trans hJ.2.1
  exact_mod_cast hpos

/-- Every admissible kernel is almost everywhere strongly measurable with respect to Lebesgue
measure on $\mathbb{R}^N$. -/
theorem IsAdmissibleKernel.aestronglyMeasurable {N : ℕ} {θ : ℝ}
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsAdmissibleKernel θ J) :
    MeasureTheory.AEStronglyMeasurable J MeasureTheory.volume := by
  have hdim := hJ.one_le_dim
  rw [isAdmissibleKernel_iff] at hJ
  exact aestronglyMeasurable_of_contDiffOn_compl_zero hdim hJ.2.2.1

/-- Change of variables $y = x - z$ in `kernelConv`:
$(J * f)(x) = \int_{\mathbb{R}^N} J(y) f(x - y)\, dy$. -/
theorem kernelConv_eq_integral_sub_right {N : ℕ} (J f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    kernelConv J f x = ∫ y, J y * f (x - y) := by
  rw [kernelConv_apply, ← integral_sub_left_eq_self (fun y ↦ J y * f (x - y)) volume x]
  simp only [sub_sub_cancel]

/-- Linearity of `kernelConv` in scalar multiples of the right factor. -/
theorem kernelConv_const_mul {N : ℕ} (J : EuclideanSpace ℝ (Fin N) → ℝ) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    kernelConv J (fun z ↦ c * f z) x = c * kernelConv J f x := by
  simp only [kernelConv_apply, mul_left_comm _ c, integral_const_mul]

/-- Monotonicity of `kernelConv J · x` for kernels nonnegative outside the origin when $N \ge 1$. -/
theorem kernelConv_mono {N : ℕ} (hN : 1 ≤ N) {J f g : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hJ : ∀ z ≠ 0, 0 ≤ J z)
    (hf : MeasureTheory.Integrable (fun z ↦ J (x - z) * f z) MeasureTheory.volume)
    (hg : MeasureTheory.Integrable (fun z ↦ J (x - z) * g z) MeasureTheory.volume)
    (hfg : ∀ z, f z ≤ g z) :
    kernelConv J f x ≤ kernelConv J g x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [kernelConv_apply, kernelConv_apply]
  refine integral_mono_ae hf hg ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with z hz
  have hzx : z ≠ x := hz
  exact mul_le_mul_of_nonneg_left (hfg z) (hJ (x - z) (sub_ne_zero.mpr (Ne.symm hzx)))

/-- Nonnegativity of `kernelConv J f x` when $N \ge 1$, $J \ge 0$ away from $0$, and $f \ge 0$. -/
theorem kernelConv_nonneg {N : ℕ} (hN : 1 ≤ N) {J f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hJ : ∀ z ≠ 0, 0 ≤ J z) (hf : ∀ z, 0 ≤ f z) :
    0 ≤ kernelConv J f x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [kernelConv_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with z hz
  have hzx : z ≠ x := hz
  exact mul_nonneg (hJ (x - z) (sub_ne_zero.mpr (Ne.symm hzx))) (hf z)

/-! ### 6. Classical solution predicates -/

/-- A pair $(u, v)$ of real-valued functions on $\mathbb{R}^N$ is a positive classical solution of
the steady-state non-local Gierer-Meinhardt system if $u, v \in C^2(\mathbb{R}^N)$ are strictly
positive everywhere, the non-local proliferation integrals $J * u^p$ and $J * u^m$ are finite at
every point, the coupled elliptic equations hold pointwise on $\mathbb{R}^N$, and $u(x), v(x) \to 0$
as $\|x\| \to \infty$. -/
def IsPositiveClassicalSolution {N : ℕ} (J ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q m s lam μ : ℝ) (u v : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧
    (∀ x, 0 < u x) ∧ (∀ x, 0 < v x) ∧
    (∀ x, MeasureTheory.Integrable (fun z ↦ J (x - z) * (u z) ^ p) MeasureTheory.volume ∧
      MeasureTheory.Integrable (fun z ↦ J (x - z) * (u z) ^ m) MeasureTheory.volume) ∧
    (∀ x, -Δ u x + lam * u x = kernelConv J (fun z ↦ (u z) ^ p) x / (v x) ^ q + ρ x) ∧
    (∀ x, -Δ v x + μ * v x = kernelConv J (fun z ↦ (u z) ^ m) x / (v x) ^ s) ∧
    Filter.Tendsto u (Filter.cocompact (EuclideanSpace ℝ (Fin N))) (nhds 0) ∧
    Filter.Tendsto v (Filter.cocompact (EuclideanSpace ℝ (Fin N))) (nhds 0)

/-- Function-level unfolding of `IsPositiveClassicalSolution`. -/
theorem isPositiveClassicalSolution_def {N : ℕ} :
    IsPositiveClassicalSolution (N := N) =
      fun (J ρ : EuclideanSpace ℝ (Fin N) → ℝ) (p q m s lam μ : ℝ)
          (u v : EuclideanSpace ℝ (Fin N) → ℝ) ↦
        ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧
          (∀ x, 0 < u x) ∧ (∀ x, 0 < v x) ∧
          (∀ x, MeasureTheory.Integrable (fun z ↦ J (x - z) * (u z) ^ p) MeasureTheory.volume ∧
            MeasureTheory.Integrable (fun z ↦ J (x - z) * (u z) ^ m) MeasureTheory.volume) ∧
          (∀ x, -Δ u x + lam * u x = kernelConv J (fun z ↦ (u z) ^ p) x / (v x) ^ q + ρ x) ∧
          (∀ x, -Δ v x + μ * v x = kernelConv J (fun z ↦ (u z) ^ m) x / (v x) ^ s) ∧
          Filter.Tendsto u (Filter.cocompact (EuclideanSpace ℝ (Fin N))) (nhds 0) ∧
          Filter.Tendsto v (Filter.cocompact (EuclideanSpace ℝ (Fin N))) (nhds 0) := by rfl

@[simp, grind =]
theorem isPositiveClassicalSolution_iff {N : ℕ} {J ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    {p q m s lam μ : ℝ} {u v : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsPositiveClassicalSolution J ρ p q m s lam μ u v ↔
      ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧
        (∀ x, 0 < u x) ∧ (∀ x, 0 < v x) ∧
        (∀ x, MeasureTheory.Integrable (fun z ↦ J (x - z) * (u z) ^ p) MeasureTheory.volume ∧
          MeasureTheory.Integrable (fun z ↦ J (x - z) * (u z) ^ m) MeasureTheory.volume) ∧
        (∀ x, -Δ u x + lam * u x = kernelConv J (fun z ↦ (u z) ^ p) x / (v x) ^ q + ρ x) ∧
        (∀ x, -Δ v x + μ * v x = kernelConv J (fun z ↦ (u z) ^ m) x / (v x) ^ s) ∧
        Filter.Tendsto u (Filter.cocompact (EuclideanSpace ℝ (Fin N))) (nhds 0) ∧
        Filter.Tendsto v (Filter.cocompact (EuclideanSpace ℝ (Fin N))) (nhds 0) := by rfl

/-- A positive classical solution $w \in C^2(\mathbb{R}^N)$ of the auxiliary singular elliptic
problem $-\Delta w + \mu w = K(x) / w^s$ in $\mathbb{R}^N$ with $w(x) \to 0$ as
$\|x\| \to \infty$. -/
def IsSingularEllipticSolution {N : ℕ} (μ s : ℝ) (K w : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiff ℝ 2 w ∧ (∀ x, 0 < w x) ∧
    (∀ x, -Δ w x + μ * w x = K x / (w x) ^ s) ∧
    Filter.Tendsto w (Filter.cocompact (EuclideanSpace ℝ (Fin N))) (nhds 0)

/-- Function-level unfolding of `IsSingularEllipticSolution`. -/
theorem isSingularEllipticSolution_def {N : ℕ} :
    IsSingularEllipticSolution (N := N) =
      fun (μ s : ℝ) (K w : EuclideanSpace ℝ (Fin N) → ℝ) ↦
        ContDiff ℝ 2 w ∧ (∀ x, 0 < w x) ∧
          (∀ x, -Δ w x + μ * w x = K x / (w x) ^ s) ∧
          Filter.Tendsto w (Filter.cocompact (EuclideanSpace ℝ (Fin N))) (nhds 0) := by rfl

@[simp, grind =]
theorem isSingularEllipticSolution_iff {N : ℕ} {μ s : ℝ} {K w : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsSingularEllipticSolution μ s K w ↔
      ContDiff ℝ 2 w ∧ (∀ x, 0 < w x) ∧
        (∀ x, -Δ w x + μ * w x = K x / (w x) ^ s) ∧
        Filter.Tendsto w (Filter.cocompact (EuclideanSpace ℝ (Fin N))) (nhds 0) := by rfl

/-- Concrete $\varepsilon$-$R$ characterization of vanishing along `Filter.cocompact` on
$\mathbb{R}^N$. -/
theorem tendsto_cocompact_nhds_zero_iff {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ} :
    Filter.Tendsto f (Filter.cocompact (EuclideanSpace ℝ (Fin N))) (nhds 0) ↔
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ ‖x‖ → |f x| < ε := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro hf ε hε
    obtain ⟨K, hKc, hKsub⟩ := Filter.mem_cocompact.mp (hf ε hε)
    obtain ⟨R₀, hR₀⟩ := hKc.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin N))
    refine ⟨max R₀ 1, by positivity, fun x hx ↦ ?_⟩
    have hx_not_K : x ∉ K := fun hxK ↦ by
      have hlt : ‖x‖ < R₀ := mem_ball_zero_iff.mp (hR₀ hxK)
      linarith [le_max_left R₀ 1]
    simpa [Real.dist_eq] using hKsub hx_not_K
  · intro hf ε hε
    obtain ⟨R, hR, h⟩ := hf ε hε
    refine Filter.mem_cocompact.mpr
      ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, fun x hx ↦ ?_⟩
    have hxR : R < ‖x‖ := not_le.mp (mt mem_closedBall_zero_iff.mpr hx)
    simpa [Real.dist_eq] using h x hxR.le

end Papers.arxiv_2506_12426
