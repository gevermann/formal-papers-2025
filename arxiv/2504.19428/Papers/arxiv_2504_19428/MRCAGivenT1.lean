/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden, Robert C. Griffiths, "The
   Feller diffusion conditioned on a single ancestral founder", arXiv:2504.19428,
   https://arxiv.org/abs/2504.19428, DOI: https://doi.org/10.1016/j.tpb.2025.09.001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19428.InfT1Limit

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Joint Distribution of MRCA Time $T_2$ and Contemporaneous Population Size Given $T_1$

Formalizes the joint distribution of the population most recent common ancestor (MRCA) time $T_2$
and contemporaneous population size $X_{\mathrm{MRCA}} = X(t - T_2)$ conditioned on a fixed
initiation time $T_1 = t$ and terminal population $X(t) = x > 0$, together with its $T_1 \to \infty$
limit and critical ($\alpha = 0$) specialization in Burden and Griffiths, *The Feller diffusion
conditioned on a single ancestral founder* (`arXiv:2504.19428`), proved under standard Lean axioms
in `Papers.«arxiv-2504.19428»`.

## Main declarations

* Finite-$T_1$ MRCA joint distribution:
  `Papers.«arxiv-2504.19428».mrcaGivenT1H`,
  `Papers.«arxiv-2504.19428».integral_mrcaGivenT1H`,
  `Papers.«arxiv-2504.19428».mrcaGivenT1JointDensity`,
  `Papers.«arxiv-2504.19428».hasDerivAt_mrcaGivenT1H`,
  `Papers.«arxiv-2504.19428».mrcaGivenT1JointDensity_eq_deriv`,
  `Papers.«arxiv-2504.19428».lemma_mrcaGivenT1`,
  `Papers.«arxiv-2504.19428».integral_mrcaGivenT1JointDensity_z`,
  `Papers.«arxiv-2504.19428».integral_mrcaGivenT1JointDensity_eq_one`.
* Infinite-horizon ($T_1 \to \infty$) MRCA joint distribution:
  `Papers.«arxiv-2504.19428».mrcaInfT1JointDensity`,
  `Papers.«arxiv-2504.19428».theorem_mrcaInfT1`,
  `Papers.«arxiv-2504.19428».mrcaInfT1JointDensity_zero_alpha`,
  `Papers.«arxiv-2504.19428».integral_mrcaInfT1JointDensity_z`,
  `Papers.«arxiv-2504.19428».integral_mrcaInfT1JointDensity_eq_one`.

## Source correspondence

* Section 7 (`\label{sec:MRCAgivenX}`) of
  `paper_SingleFounder_v56_arxiv.tex`:
  - Lemma 6 (`\label{jointMRCAgivenT1}`, Fig. `MRCA_tree.pdf`):
    `mrcaGivenT1H`, `integral_mrcaGivenT1H`, `hasDerivAt_mrcaGivenT1H`,
    `mrcaGivenT1JointDensity`, `mrcaGivenT1JointDensity_eq_deriv`, `lemma_mrcaGivenT1`.
  - Remark (marginal $T_2$ integral consistency check):
    `integral_mrcaGivenT1JointDensity_z`, `integral_mrcaGivenT1JointDensity_eq_one`.
* Section 7.1 (`\label{sec:TInfLimitMRCA}`):
  - Theorem 9 (`\label{jointMRCAinfT1}`) and critical specialization ($\alpha = 0$):
    `mrcaInfT1JointDensity`, `theorem_mrcaInfT1`, `mrcaInfT1JointDensity_zero_alpha`,
    `integral_mrcaInfT1JointDensity_z`, `integral_mrcaInfT1JointDensity_eq_one`.

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Nat NNReal

namespace Papers.arxiv_2504_19428

/-! ### Helper Derivative for $\exp(-x / \beta(u; |\alpha|))$ -/

private lemma hasDerivAt_inv_fellerBeta_sub_neg {α x t u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v ↦ Real.exp (-x * ((fellerBeta |α| v)⁻¹ - (fellerBeta |α| t)⁻¹)))
      ((x * fellerMu |α| u / (2 * fellerBeta |α| u)) *
        Real.exp (-x * ((fellerBeta |α| u)⁻¹ - (fellerBeta |α| t)⁻¹))) u := by
  have hinv : HasDerivAt (fun v ↦ -x * ((fellerBeta |α| v)⁻¹ - (fellerBeta |α| t)⁻¹))
      (-x * -(fellerMu |α| u / (2 * fellerBeta |α| u))) u :=
    ((hasDerivAt_inv_fellerBeta |α| hu).sub_const _).const_mul (-x)
  convert hinv.exp using 1
  ring

/-! ### Finite-$T_1$ Joint Density of $(T_2, X_{\mathrm{MRCA}})$ -/

/-- The intermediate joint density
$H(t, s, u; x, z) = \frac{d}{dz}\mathbb{P}(X(t - s) \le z, A_\infty(u) = 1 \mid T_1 = t, X(t) = x)$
for $0 < u \le s < t$ and $x, z > 0$:
$$H(t, s, u; x, z) = \frac{\mu(s; |\alpha|)\,\beta(t; |\alpha|)\,\mu(t - s; |\alpha|)}
{\beta(s; |\alpha|)\,\mu(t; |\alpha|)\,\beta(t - s; |\alpha|)}
z\,e^{-z U(t, s; |\alpha|)} e^{-x (\beta(u; |\alpha|)^{-1} - \beta(t; |\alpha|)^{-1})}.$$ -/
def mrcaGivenT1H (α t x s u z : ℝ) : ℝ :=
  if 0 < u ∧ u ≤ s ∧ s < t ∧ 0 < z then
    (fellerMu |α| s * fellerBeta |α| t * fellerMu |α| (t - s) /
      (fellerBeta |α| s * fellerMu |α| t * fellerBeta |α| (t - s))) *
      z * Real.exp (-z * fellerU |α| t s) *
      Real.exp (-x * ((fellerBeta |α| u)⁻¹ - (fellerBeta |α| t)⁻¹))
  else 0

/-- Definitional unfolding of `mrcaGivenT1H`. -/
theorem mrcaGivenT1H_def (α t x s u z : ℝ) :
    mrcaGivenT1H α t x s u z =
      if 0 < u ∧ u ≤ s ∧ s < t ∧ 0 < z then
        (fellerMu |α| s * fellerBeta |α| t * fellerMu |α| (t - s) /
          (fellerBeta |α| s * fellerMu |α| t * fellerBeta |α| (t - s))) *
          z * Real.exp (-z * fellerU |α| t s) *
          Real.exp (-x * ((fellerBeta |α| u)⁻¹ - (fellerBeta |α| t)⁻¹))
      else 0 :=
  (rfl)

/-- Evaluation of `mrcaGivenT1H` on its support $0 < u \le s < t$ and $z > 0$. -/
@[simp, grind =]
theorem mrcaGivenT1H_of_mem (α t x : ℝ) {s u z : ℝ} (hu : 0 < u) (hus : u ≤ s) (hst : s < t)
    (hz : 0 < z) :
    mrcaGivenT1H α t x s u z =
      (fellerMu |α| s * fellerBeta |α| t * fellerMu |α| (t - s) /
        (fellerBeta |α| s * fellerMu |α| t * fellerBeta |α| (t - s))) *
        z * Real.exp (-z * fellerU |α| t s) *
        Real.exp (-x * ((fellerBeta |α| u)⁻¹ - (fellerBeta |α| t)⁻¹)) := by
  simp [mrcaGivenT1H_def, hu, hus, hst, hz]

private lemma mrcaGivenT1H_eq_signed (α : ℝ) {t x s u z : ℝ} (hu : 0 < u) (hus : u < s)
    (hst : s < t) (hz : 0 < z) :
    (fellerMu α s * fellerBeta α t * fellerMu α (t - s) /
        (fellerBeta α s * fellerMu α t * fellerBeta α (t - s))) *
        z * Real.exp (-z * fellerU α t s) *
        Real.exp (-x * ((fellerBeta α u)⁻¹ - (fellerBeta α t)⁻¹)) =
      mrcaGivenT1H α t x s u z := by
  have hs := lt_trans hu hus
  have ht := lt_trans hs hst
  have hts := sub_pos.mpr hst
  rw [mrcaGivenT1H_of_mem α t x hu hus.le hst hz, fellerU_abs α hs hst,
    inv_fellerBeta_sub_abs α hu ht]
  have hr1 : fellerMu α s / fellerBeta α s = fellerMu |α| s / fellerBeta |α| s :=
    fellerMu_div_fellerBeta_abs α hs
  have hr2 : fellerBeta α t / fellerMu α t = fellerBeta |α| t / fellerMu |α| t := by
    have h := fellerMu_div_fellerBeta_abs α ht
    rw [← inv_div (fellerMu α t) (fellerBeta α t), ← inv_div (fellerMu |α| t) (fellerBeta |α| t), h]
  have hr3 : fellerMu α (t - s) / fellerBeta α (t - s) =
      fellerMu |α| (t - s) / fellerBeta |α| (t - s) :=
    fellerMu_div_fellerBeta_abs α hts
  have hfac : fellerMu α s * fellerBeta α t * fellerMu α (t - s) /
      (fellerBeta α s * fellerMu α t * fellerBeta α (t - s)) =
      fellerMu |α| s * fellerBeta |α| t * fellerMu |α| (t - s) /
        (fellerBeta |α| s * fellerMu |α| t * fellerBeta |α| (t - s)) := by
    calc
      fellerMu α s * fellerBeta α t * fellerMu α (t - s) /
          (fellerBeta α s * fellerMu α t * fellerBeta α (t - s))
        = (fellerMu α s / fellerBeta α s) * (fellerBeta α t / fellerMu α t) *
            (fellerMu α (t - s) / fellerBeta α (t - s)) := by ring
      _ = (fellerMu |α| s / fellerBeta |α| s) * (fellerBeta |α| t / fellerMu |α| t) *
            (fellerMu |α| (t - s) / fellerBeta |α| (t - s)) := by rw [hr1, hr2, hr3]
      _ = _ := by ring
  rw [hfac]

/-- Pre-limit Chapman–Kolmogorov integral and small-founder $x_0 \to 0^+$ limit yielding the
intermediate joint density `mrcaGivenT1H α t x s u z` for $0 < u < s < t$ and $x, z > 0$. -/
theorem integral_mrcaGivenT1H (α : ℝ) {t x s u z : ℝ} (hu : 0 < u) (hus : u < s) (hst : s < t)
    (hz : 0 < z) (hx : 0 < x) :
    Tendsto (fun x₀ ↦
      (fellerRegularDensity α x₀ z (t - s) *
        ∫ ζ in Set.Ioi (0 : ℝ), fellerRegularDensity α z ζ (s - u) * fellerTerm α 1 ζ x u) /
        fellerRegularDensity α x₀ x t)
      (𝓝[>] 0) (𝓝 (mrcaGivenT1H α t x s u z)) := by
  have hs := lt_trans hu hus
  have ht := lt_trans hs hst
  have hts := sub_pos.mpr hst
  have hnum_part := fellerRegularDensity_div_x0_tendsto α hz hts
  have hden_part := fellerRegularDensity_div_x0_tendsto α hx ht
  have hden_ne : fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t) ≠ 0 := by
    have := fellerMu_pos α ht
    have := fellerBeta_pos α ht
    positivity
  have hquot := (hnum_part.div hden_part hden_ne).mul_const
    ((fellerMu α s / fellerBeta α s) * z * Real.exp (-z * fellerMu α s) *
      Real.exp (-x / fellerBeta α u))
  have hlim_eq :
      ((fellerMu α (t - s) / fellerBeta α (t - s) * Real.exp (-z / fellerBeta α (t - s))) /
          (fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t))) *
        ((fellerMu α s / fellerBeta α s) * z * Real.exp (-z * fellerMu α s) *
          Real.exp (-x / fellerBeta α u)) =
      mrcaGivenT1H α t x s u z := by
    rw [← mrcaGivenT1H_eq_signed α hu hus hst hz]
    have hμt := fellerMu_pos α ht
    have hβt := fellerBeta_pos α ht
    have hβts := fellerBeta_pos α hts
    have hβs := fellerBeta_pos α hs
    have hexp1 : Real.exp (-z / fellerBeta α (t - s)) * Real.exp (-z * fellerMu α s) =
        Real.exp (-z * fellerU α t s) := by
      rw [← Real.exp_add, fellerU_def]; congr 1; ring
    have hexp2 : Real.exp (-x / fellerBeta α u) / Real.exp (-x / fellerBeta α t) =
        Real.exp (-x * ((fellerBeta α u)⁻¹ - (fellerBeta α t)⁻¹)) := by
      rw [← Real.exp_sub]; congr 1; ring
    calc
      ((fellerMu α (t - s) / fellerBeta α (t - s) * Real.exp (-z / fellerBeta α (t - s))) /
          (fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t))) *
          ((fellerMu α s / fellerBeta α s) * z * Real.exp (-z * fellerMu α s) *
            Real.exp (-x / fellerBeta α u))
        = (fellerMu α s * fellerBeta α t * fellerMu α (t - s) /
            (fellerBeta α s * fellerMu α t * fellerBeta α (t - s))) * z *
            (Real.exp (-z / fellerBeta α (t - s)) * Real.exp (-z * fellerMu α s)) *
            (Real.exp (-x / fellerBeta α u) / Real.exp (-x / fellerBeta α t)) := by
          field_simp [hμt.ne', hβt.ne', hβts.ne', hβs.ne', (Real.exp_pos _).ne']
      _ = _ := by rw [hexp1, hexp2]
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x₀ (hx₀ : 0 < x₀)
  rw [integral_fellerRegularDensity_mul_fellerTerm_one α hu hus hz hx]
  dsimp only [Pi.div_apply]
  field_simp [hx₀.ne']

/-- Joint probability density of the MRCA time $T_2$ and contemporaneous population size
$X_{\mathrm{MRCA}}$ conditioned on $T_1 = t$ and $X(t) = x > 0$, supported on $0 < s < t$ and
$z > 0$:
$$f_{T_2, X_{\mathrm{MRCA}}}(s, z; t, x) =
\frac{1}{2} \frac{\mu(s; |\alpha|)^2\,\beta(t; |\alpha|)\,\mu(t - s; |\alpha|)}
{\beta(s; |\alpha|)^2\,\mu(t; |\alpha|)\,\beta(t - s; |\alpha|)}
z\,x\,e^{-z U(t, s; |\alpha|)} e^{-x (\beta(s; |\alpha|)^{-1} - \beta(t; |\alpha|)^{-1})}.$$ -/
def mrcaGivenT1JointDensity (α t x s z : ℝ) : ℝ :=
  if 0 < s ∧ s < t ∧ 0 < z then
    (1 / 2) *
      ((fellerMu |α| s ^ 2 * fellerBeta |α| t * fellerMu |α| (t - s)) /
        (fellerBeta |α| s ^ 2 * fellerMu |α| t * fellerBeta |α| (t - s))) *
      z * x * Real.exp (-z * fellerU |α| t s) *
      Real.exp (-x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹))
  else 0

/-- Definitional unfolding of `mrcaGivenT1JointDensity`. -/
theorem mrcaGivenT1JointDensity_def (α t x s z : ℝ) :
    mrcaGivenT1JointDensity α t x s z =
      if 0 < s ∧ s < t ∧ 0 < z then
        (1 / 2) *
          ((fellerMu |α| s ^ 2 * fellerBeta |α| t * fellerMu |α| (t - s)) /
            (fellerBeta |α| s ^ 2 * fellerMu |α| t * fellerBeta |α| (t - s))) *
          z * x * Real.exp (-z * fellerU |α| t s) *
          Real.exp (-x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹))
      else 0 :=
  (rfl)

/-- Evaluation of `mrcaGivenT1JointDensity` on its support $0 < s < t$ and $z > 0$. -/
@[simp, grind =]
theorem mrcaGivenT1JointDensity_of_mem (α t x : ℝ) {s z : ℝ} (hs : 0 < s) (hst : s < t)
    (hz : 0 < z) :
    mrcaGivenT1JointDensity α t x s z =
      (1 / 2) *
        ((fellerMu |α| s ^ 2 * fellerBeta |α| t * fellerMu |α| (t - s)) /
          (fellerBeta |α| s ^ 2 * fellerMu |α| t * fellerBeta |α| (t - s))) *
        z * x * Real.exp (-z * fellerU |α| t s) *
        Real.exp (-x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹)) := by
  simp [mrcaGivenT1JointDensity_def, hs, hst, hz]

/-- `mrcaGivenT1JointDensity` vanishes outside $0 < s < t$ and $z > 0$. -/
theorem mrcaGivenT1JointDensity_of_notMem (α t x s z : ℝ) (h : ¬(0 < s ∧ s < t ∧ 0 < z)) :
    mrcaGivenT1JointDensity α t x s z = 0 := by
  simp [mrcaGivenT1JointDensity_def, h]

/-- Nonnegativity of `mrcaGivenT1JointDensity` for $x \ge 0$. -/
theorem mrcaGivenT1JointDensity_nonneg (α t : ℝ) {x : ℝ} (hx : 0 ≤ x) (s z : ℝ) :
    0 ≤ mrcaGivenT1JointDensity α t x s z := by
  rw [mrcaGivenT1JointDensity_def]
  split_ifs with h
  · have hμs := fellerMu_pos |α| h.1
    have hβs := fellerBeta_pos |α| h.1
    have ht := lt_trans h.1 h.2.1
    have hμt := fellerMu_pos |α| ht
    have hβt := fellerBeta_pos |α| ht
    have hts := sub_pos.mpr h.2.1
    have hμts := fellerMu_pos |α| hts
    have hβts := fellerBeta_pos |α| hts
    have hz := h.2.2
    positivity
  · exact le_rfl

/-- Partial derivative in $u$ of the smooth interior expression of $H(t, s, u; x, z)$ evaluated at
$u = s$ equals `mrcaGivenT1JointDensity α t x s z`. -/
theorem hasDerivAt_mrcaGivenT1H (α t x : ℝ) {s z : ℝ} (hs : 0 < s) (hst : s < t) (hz : 0 < z) :
    HasDerivAt
      (fun u ↦ (fellerMu |α| s * fellerBeta |α| t * fellerMu |α| (t - s) /
          (fellerBeta |α| s * fellerMu |α| t * fellerBeta |α| (t - s))) *
          z * Real.exp (-z * fellerU |α| t s) *
          Real.exp (-x * ((fellerBeta |α| u)⁻¹ - (fellerBeta |α| t)⁻¹)))
      (mrcaGivenT1JointDensity α t x s z) s := by
  have h1 := (hasDerivAt_inv_fellerBeta_sub_neg (α := α) (x := x) (t := t) hs).const_mul
    ((fellerMu |α| s * fellerBeta |α| t * fellerMu |α| (t - s) /
      (fellerBeta |α| s * fellerMu |α| t * fellerBeta |α| (t - s))) *
      z * Real.exp (-z * fellerU |α| t s))
  rw [mrcaGivenT1JointDensity_of_mem α t x hs hst hz]
  convert h1 using 1
  have hβs := fellerBeta_pos |α| hs
  have hμt := fellerMu_pos |α| (lt_trans hs hst)
  have hβts := fellerBeta_pos |α| (sub_pos.mpr hst)
  field_simp [hβs.ne', hμt.ne', hβts.ne']

/-- Within-interval derivative $\frac{\partial H}{\partial u}(t, s, u)\big|_{u = s}$ on $(0, s]$ of
`mrcaGivenT1H α t x s u z` equals `mrcaGivenT1JointDensity α t x s z` for $0 < s < t$ and
$z > 0$. -/
theorem mrcaGivenT1JointDensity_eq_deriv (α t x : ℝ) {s z : ℝ} (hs : 0 < s) (hst : s < t)
    (hz : 0 < z) :
    derivWithin (fun u ↦ mrcaGivenT1H α t x s u z) (Set.Ioc 0 s) s =
      mrcaGivenT1JointDensity α t x s z := by
  have hsmooth := (hasDerivAt_mrcaGivenT1H α t x hs hst hz).hasDerivWithinAt (s := Set.Ioc 0 s)
  have heq : Set.EqOn (fun u ↦ mrcaGivenT1H α t x s u z)
      (fun u ↦ (fellerMu |α| s * fellerBeta |α| t * fellerMu |α| (t - s) /
          (fellerBeta |α| s * fellerMu |α| t * fellerBeta |α| (t - s))) *
          z * Real.exp (-z * fellerU |α| t s) *
          Real.exp (-x * ((fellerBeta |α| u)⁻¹ - (fellerBeta |α| t)⁻¹)))
      (Set.Ioc 0 s) := fun u hu ↦
    mrcaGivenT1H_of_mem α t x hu.1 hu.2 hst hz
  have hs_mem : s ∈ Set.Ioc (0 : ℝ) s := ⟨hs, le_rfl⟩
  have hdw := hsmooth.congr heq (heq hs_mem)
  have hu_eq : UniqueDiffWithinAt ℝ (Set.Ioc (0 : ℝ) s) s :=
    uniqueDiffOn_Ioc 0 s s hs_mem
  exact hdw.derivWithin hu_eq

/-- Drift-sign invariance of `mrcaGivenT1JointDensity` on its support $0 < s < t$ and $z > 0$. -/
theorem lemma_mrcaGivenT1 (α t x : ℝ) {s z : ℝ} (hs : 0 < s) (hst : s < t) (hz : 0 < z) :
    mrcaGivenT1JointDensity α t x s z =
      mrcaGivenT1JointDensity (-α) t x s z := by
  simp only [mrcaGivenT1JointDensity_of_mem _ t x hs hst hz, abs_neg]

/-- Integrating `mrcaGivenT1JointDensity α t x s z` over $z \in (0, \infty)$ recovers the marginal
density `singleFounderCoalescentDensity α t x 2 s` of $T_2$ for $0 < s < t$. -/
theorem integral_mrcaGivenT1JointDensity_z (α : ℝ) {t x s : ℝ} (hs : 0 < s) (hst : s < t) :
    ∫ z in Set.Ioi (0 : ℝ), mrcaGivenT1JointDensity α t x s z =
      singleFounderCoalescentDensity α t x 2 s := by
  have ht := lt_trans hs hst
  have hts := sub_pos.mpr hst
  have hU := fellerU_pos |α| hs hst
  have hβs := fellerBeta_pos |α| hs
  have hβt := fellerBeta_pos |α| ht
  have hμt := fellerMu_pos |α| ht
  have hβts := fellerBeta_pos |α| hts
  let C : ℝ := (1 / 2) *
    ((fellerMu |α| s ^ 2 * fellerBeta |α| t * fellerMu |α| (t - s)) /
      (fellerBeta |α| s ^ 2 * fellerMu |α| t * fellerBeta |α| (t - s))) *
    x * Real.exp (-x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹))
  have heq : Set.EqOn (fun z ↦ mrcaGivenT1JointDensity α t x s z)
      (fun z ↦ C * (z ^ 1 * Real.exp (-(fellerU |α| t s * z)))) (Set.Ioi 0) := by
    intro z hz
    dsimp only
    rw [mrcaGivenT1JointDensity_of_mem α t x hs hst (Set.mem_Ioi.mp hz)]
    dsimp only [C]
    have hexp : Real.exp (-z * fellerU |α| t s) = Real.exp (-(fellerU |α| t s * z)) := by
      congr 1; ring
    rw [hexp, pow_one]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_pow_mul_exp_neg_Ioi 1 hU, Nat.factorial_one, Nat.cast_one,
    singleFounderCoalescentDensity_of_mem α t x le_rfl hs hst, Nat.sub_self, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, one_mul, singleFounderEta_def]
  have hId2 : (fellerMu |α| s / fellerBeta |α| s) * (fellerU |α| t s ^ (1 + 1))⁻¹ *
      (fellerMu |α| (t - s) / fellerBeta |α| (t - s)) =
      fellerMu |α| t / fellerBeta |α| t := by
    simpa only [Nat.reduceAdd] using fellerU_identity2 |α| hs hst
  dsimp only [C]
  have hU_ne := hU.ne'
  calc
    (1 / 2) * ((fellerMu |α| s ^ 2 * fellerBeta |α| t * fellerMu |α| (t - s)) /
        (fellerBeta |α| s ^ 2 * fellerMu |α| t * fellerBeta |α| (t - s))) *
        x * Real.exp (-x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹)) *
        (1 / fellerU |α| t s ^ (1 + 1))
      = (fellerMu |α| s / (2 * fellerBeta |α| s)) * (fellerBeta |α| t / fellerMu |α| t) *
          ((fellerMu |α| s / fellerBeta |α| s) * (fellerU |α| t s ^ (1 + 1))⁻¹ *
            (fellerMu |α| (t - s) / fellerBeta |α| (t - s))) *
          x * Real.exp (-(x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹))) := by
        have harg : -x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹) =
            -(x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹)) := by ring
        rw [harg]
        field_simp [hβs.ne', hμt.ne', hβts.ne', hU_ne]
    _ = (fellerMu |α| s / (2 * fellerBeta |α| s)) * (fellerBeta |α| t / fellerMu |α| t) *
          (fellerMu |α| t / fellerBeta |α| t) *
          x * Real.exp (-(x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹))) := by rw [hId2]
    _ = _ := by field_simp [hβs.ne', hμt.ne', hβt.ne']

/-- Joint normalization of `mrcaGivenT1JointDensity` on $(0, t) \times (0, \infty)$ for $t > 0$ and
$x > 0$: $\int_0^t \int_0^\infty f_{T_2, X_{\mathrm{MRCA}}}(s, z; t, x)\,dz\,ds = 1$. -/
theorem integral_mrcaGivenT1JointDensity_eq_one (α : ℝ) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    ∫ s in Set.Ioo (0 : ℝ) t, ∫ z in Set.Ioi (0 : ℝ), mrcaGivenT1JointDensity α t x s z = 1 := by
  have heq : Set.EqOn
      (fun s ↦ ∫ z in Set.Ioi (0 : ℝ), mrcaGivenT1JointDensity α t x s z)
      (singleFounderCoalescentDensity α t x 2) (Set.Ioo 0 t) := fun s hs ↦
    integral_mrcaGivenT1JointDensity_z α hs.1 hs.2
  rw [setIntegral_congr_fun measurableSet_Ioo heq]
  exact integral_singleFounderCoalescentDensity_eq_one α ht hx le_rfl

/-! ### Infinite-Horizon ($T_1 \to \infty$) Limit of $(T_2, X_{\mathrm{MRCA}})$ -/

/-- Limiting joint probability density of $(T_2, X_{\mathrm{MRCA}})$ as $T_1 \to \infty$
conditioned on $X(T_1) = x > 0$, supported on $s > 0$ and $z > 0$:
$$f_{T_2, X_{\mathrm{MRCA}}}^{\mathrm{inf}\,T_1}(s, z; x) =
\frac{\mu(s; |\alpha|)}{2\beta(s; |\alpha|)} x e^{-x / \beta(s; |\alpha|)} \cdot
\mu(s; |\alpha|)^2 z e^{-z \mu(s; |\alpha|)}.$$ -/
def mrcaInfT1JointDensity (α x s z : ℝ) : ℝ :=
  if 0 < s ∧ 0 < z then
    (fellerMu |α| s / (2 * fellerBeta |α| s)) * x * Real.exp (-x / fellerBeta |α| s) *
      (fellerMu |α| s ^ 2 * z * Real.exp (-z * fellerMu |α| s))
  else 0

/-- Definitional unfolding of `mrcaInfT1JointDensity`. -/
theorem mrcaInfT1JointDensity_def (α x s z : ℝ) :
    mrcaInfT1JointDensity α x s z =
      if 0 < s ∧ 0 < z then
        (fellerMu |α| s / (2 * fellerBeta |α| s)) * x * Real.exp (-x / fellerBeta |α| s) *
          (fellerMu |α| s ^ 2 * z * Real.exp (-z * fellerMu |α| s))
      else 0 :=
  (rfl)

/-- Evaluation of `mrcaInfT1JointDensity` on its support $s > 0$ and $z > 0$. -/
@[simp, grind =]
theorem mrcaInfT1JointDensity_of_pos (α x : ℝ) {s z : ℝ} (hs : 0 < s) (hz : 0 < z) :
    mrcaInfT1JointDensity α x s z =
      (fellerMu |α| s / (2 * fellerBeta |α| s)) * x * Real.exp (-x / fellerBeta |α| s) *
        (fellerMu |α| s ^ 2 * z * Real.exp (-z * fellerMu |α| s)) := by
  simp [mrcaInfT1JointDensity_def, hs, hz]

/-- `mrcaInfT1JointDensity` vanishes outside $(0, \infty) \times (0, \infty)$. -/
theorem mrcaInfT1JointDensity_of_notMem (α x s z : ℝ) (h : ¬(0 < s ∧ 0 < z)) :
    mrcaInfT1JointDensity α x s z = 0 := by
  simp [mrcaInfT1JointDensity_def, h]

/-- Nonnegativity of `mrcaInfT1JointDensity` for $x \ge 0$. -/
theorem mrcaInfT1JointDensity_nonneg (α : ℝ) {x : ℝ} (hx : 0 ≤ x) (s z : ℝ) :
    0 ≤ mrcaInfT1JointDensity α x s z := by
  rw [mrcaInfT1JointDensity_def]
  split_ifs with h
  · have hμ := fellerMu_pos |α| h.1
    have hβ := fellerBeta_pos |α| h.1
    have hz := h.2
    positivity
  · exact le_rfl

/-- Pointwise infinite-horizon limit of `mrcaGivenT1JointDensity` as $t \to \infty$: for all
$\alpha, x \in \mathbb{R}$ and $s > 0$, $z > 0$,
$$\lim_{t \to \infty} f_{T_2, X_{\mathrm{MRCA}}}(s, z; t, x) =
f_{T_2, X_{\mathrm{MRCA}}}^{\mathrm{inf}\,T_1}(s, z; x).$$ -/
theorem theorem_mrcaInfT1 (α x : ℝ) {s z : ℝ} (hs : 0 < s) (hz : 0 < z) :
    Tendsto (fun t ↦ mrcaGivenT1JointDensity α t x s z) atTop
      (𝓝 (mrcaInfT1JointDensity α x s z)) := by
  have hev : (fun t ↦ mrcaGivenT1JointDensity α t x s z) =ᶠ[atTop] fun t ↦
      (1 / 2) * (fellerMu |α| s ^ 2 / fellerBeta |α| s ^ 2) *
        (fellerBeta |α| t / fellerBeta |α| (t - s)) *
        (fellerMu |α| (t - s) / fellerMu |α| t) * z * x *
        Real.exp (-z * fellerU |α| t s) *
        Real.exp (-x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹)) := by
    filter_upwards [eventually_gt_atTop s] with t hst
    have hβs := fellerBeta_pos |α| hs
    have hμt := fellerMu_pos |α| (lt_trans hs hst)
    have hβts := fellerBeta_pos |α| (sub_pos.mpr hst)
    rw [mrcaGivenT1JointDensity_of_mem α t x hs hst hz]
    field_simp [hβs.ne', hμt.ne', hβts.ne']
  refine Tendsto.congr' hev.symm ?_
  rw [mrcaInfT1JointDensity_of_pos α x hs hz]
  have hβ_lim := tendsto_fellerBeta_div_fellerBeta_sub_atTop α s
  have hμ_lim := tendsto_fellerMu_sub_div_fellerMu_atTop α s
  have hU_lim : Tendsto (fun t ↦ Real.exp (-z * fellerU |α| t s)) atTop
      (𝓝 (Real.exp (-z * fellerMu |α| s))) :=
    (Real.continuous_exp.tendsto _).comp ((tendsto_fellerU_abs_atTop α s).const_mul (-z))
  have hinv_lim : Tendsto (fun t ↦ Real.exp (-x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹)))
      atTop (𝓝 (Real.exp (-x / fellerBeta |α| s))) := by
    have h1 := ((tendsto_const_nhds (x := (fellerBeta |α| s)⁻¹)).sub
      (tendsto_inv_fellerBeta_abs_atTop α)).const_mul (-x)
    simpa [Function.comp_def, sub_zero, ← div_eq_mul_inv, neg_div] using
      (Real.continuous_exp.tendsto _).comp h1
  have hprod := ((((((hβ_lim.const_mul
      ((1 / 2) * (fellerMu |α| s ^ 2 / fellerBeta |α| s ^ 2))).mul hμ_lim).mul_const z).mul_const
      x).mul hU_lim).mul hinv_lim)
  convert hprod using 1
  have hmb : Real.exp (|α| * s) = fellerMu |α| s * fellerBeta |α| s :=
    (fellerMu_mul_fellerBeta |α| hs).symm
  have hβs := fellerBeta_pos |α| hs
  rw [hmb]
  field_simp [hβs.ne']

/-- Critical specialization ($\alpha = 0$) of `mrcaInfT1JointDensity` for $s > 0$ and $z > 0$:
$$f_{T_2, X_{\mathrm{MRCA}}}^{\mathrm{inf}\,T_1}(s, z; x) =
\frac{8}{s^4} z x e^{-2(x + z) / s}.$$ -/
theorem mrcaInfT1JointDensity_zero_alpha (x : ℝ) {s z : ℝ} (hs : 0 < s) (hz : 0 < z) :
    mrcaInfT1JointDensity 0 x s z =
      (8 / s ^ 4) * z * x * Real.exp (-2 * (x + z) / s) := by
  rw [mrcaInfT1JointDensity_of_pos 0 x hs hz]
  simp only [abs_zero, fellerMu_zero_left, fellerBeta_zero_left]
  have hexp : Real.exp (-x / (s / 2)) * Real.exp (-z * (2 / s)) =
      Real.exp (-2 * (x + z) / s) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hs.ne']
    ring
  calc
    2 / s / (2 * (s / 2)) * x * Real.exp (-x / (s / 2)) *
        ((2 / s) ^ 2 * z * Real.exp (-z * (2 / s)))
      = 2 / s / (2 * (s / 2)) * (2 / s) ^ 2 * z * x *
          (Real.exp (-x / (s / 2)) * Real.exp (-z * (2 / s))) := by ring
    _ = (8 / s ^ 4) * z * x * Real.exp (-2 * (x + z) / s) := by
        rw [hexp]
        field_simp [hs.ne']
        ring

/-- Marginal $T_2$ density obtained from `mrcaInfT1JointDensity` by integrating out $z > 0$: equals
`infT1CoalescentDensity α x 2 s` for $s > 0$. -/
theorem integral_mrcaInfT1JointDensity_z (α x : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ z in Set.Ioi (0 : ℝ), mrcaInfT1JointDensity α x s z =
      infT1CoalescentDensity α x 2 s := by
  have hμ := fellerMu_pos |α| hs
  let c : ℝ := (fellerMu |α| s / (2 * fellerBeta |α| s)) * x * Real.exp (-x / fellerBeta |α| s)
  have heq : Set.EqOn (fun z ↦ mrcaInfT1JointDensity α x s z)
      (fun z ↦ (c * fellerMu |α| s ^ 2) * (z ^ 1 * Real.exp (-(fellerMu |α| s * z))))
      (Set.Ioi 0) := fun z hz ↦ by
    dsimp only
    rw [mrcaInfT1JointDensity_of_pos α x hs (Set.mem_Ioi.mp hz)]
    dsimp only [c]
    have hexp : Real.exp (-z * fellerMu |α| s) = Real.exp (-(fellerMu |α| s * z)) := by
      congr 1; ring
    rw [hexp, pow_one]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_pow_mul_exp_neg_Ioi 1 hμ, Nat.factorial_one, Nat.cast_one,
    infT1CoalescentDensity_of_mem α x le_rfl hs, Nat.sub_self, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, one_mul]
  dsimp only [c]
  have hβ := fellerBeta_pos |α| hs
  field_simp [hμ.ne', hβ.ne']
  ring

/-- Joint normalization of `mrcaInfT1JointDensity` over $(0, \infty) \times (0, \infty)$ for
$x > 0$. -/
theorem integral_mrcaInfT1JointDensity_eq_one (α : ℝ) {x : ℝ} (hx : 0 < x) :
    ∫ s in Set.Ioi (0 : ℝ), ∫ z in Set.Ioi (0 : ℝ), mrcaInfT1JointDensity α x s z = 1 := by
  have heq : Set.EqOn
      (fun s ↦ ∫ z in Set.Ioi (0 : ℝ), mrcaInfT1JointDensity α x s z)
      (infT1CoalescentDensity α x 2) (Set.Ioi 0) := fun s hs ↦
    integral_mrcaInfT1JointDensity_z α x hs
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  exact integral_infT1CoalescentDensity_eq_one α hx le_rfl

end Papers.arxiv_2504_19428

end
