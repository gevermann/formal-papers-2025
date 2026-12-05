module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiliang Deng, Haiyang Liu, Xiaofei Guan,
   Zhiyuan Wang, Xiaomei Yang, "A persistent-homology-based Bayesian prior for potential
   coefficient reconstruction in an elliptic PDE", arXiv:2504.01360,
   https://arxiv.org/abs/2504.01360, DOI: https://doi.org/10.1007/s11222-026-10890-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Spectrum.Interval
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Elliptic PDE Forward Problem, Admissible Potentials, and Stability (`arXiv:2504.01360`, §1)

Formalization of Section 1 (`\label{sec1}`, `sn-article.tex`,
lines 223–242) of `arXiv:2504.01360` (`v3`): admissible potentials $K$ (`\eqref{eqnK}`),
$L^2(\Omega)$ inclusion and $1$-Lipschitz clamping, weak Dirichlet solutions of
$-\Delta u + q u = f$ (`\eqref{eqn1.1}`), uniform $L^\infty(\Omega)$ bounds, interior continuity
of `preciseRepresentative`, $L^2 \to H^1_0$ and pointwise observation (`\eqref{eqn1.2}`) global
Lipschitz stability for $d = n + 1 \le 3$, and a $(0, 1)$ non-vacuity witness.

## Main declarations

* `Papers.«arxiv-2504.01360».admissiblePotentialSet`,
  `Papers.«arxiv-2504.01360».admissiblePotentialL2Set`,
  `Papers.«arxiv-2504.01360».admissiblePotentialToL2`,
  `Papers.«arxiv-2504.01360».clampFun`, `Papers.«arxiv-2504.01360».clampPotentialL2`.
* `Papers.«arxiv-2504.01360».existsUnique_ellipticWeakSolution`,
  `Papers.«arxiv-2504.01360».ellipticWeakSolution`,
  `Papers.«arxiv-2504.01360».ellipticWeakSolutionL2`,
  `Papers.«arxiv-2504.01360».norm_ellipticWeakSolution_le`.
* `Papers.«arxiv-2504.01360».exists_ae_abs_value_ellipticWeakSolution_le`,
  `Papers.«arxiv-2504.01360».continuousOn_preciseRepresentative_ellipticWeakSolution`,
  `Papers.«arxiv-2504.01360».exists_lipschitz_ellipticWeakSolutionL2`.
* `Papers.«arxiv-2504.01360».ellipticPointwiseForward`,
  `Papers.«arxiv-2504.01360».exists_norm_ellipticPointwiseForward_le`,
  `Papers.«arxiv-2504.01360».exists_lipschitz_ellipticPointwiseForward`,
  `Papers.«arxiv-2504.01360».ellipticNoisyObservation`,
  `Papers.«arxiv-2504.01360».unitInterval_ellipticForward_nonvacuity`.

## Source correspondence

* `sn-article.tex`, Section 1 (`\label{sec1}`, lines 223–242):
  `\eqref{eqnK}`, `\eqref{eqn1.1}`, `\eqref{eqn1.2}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_01360

open Bornology Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.MeasureTheory
open TauCeti.PDE
open scoped Distributions ENNReal NNReal RealInnerProductSpace Topology

/-- Abbreviation for the `d`-dimensional real Euclidean Hilbert space $\mathbb{R}^d$. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Underlying open subset of $\mathbb{R}^d$ associated with an open domain `Ω`. -/
abbrev domSet (d : ℕ) (Ω : Opens (Euc d)) : Set (Euc d) := (Ω : Set (Euc d))

/-- Lebesgue measure on $\mathbb{R}^d$ restricted to the open domain `Ω`. -/
abbrev domMeas (d : ℕ) (Ω : Opens (Euc d)) : Measure (Euc d) :=
  volume.restrict (Ω : Set (Euc d))

/-! ### 1. Admissible Potentials (`\eqref{eqnK}`), `L²(Ω)` Inclusion, and Clamping -/

section AdmissiblePotentials

/-- Admissible $L^\infty(\Omega)$ potential set (`\eqref{eqnK}`). -/
def admissiblePotentialSet {d : ℕ} (Ω : Opens (Euc d)) (c₀ c₁ : ℝ) :
    Set (Lp ℝ ∞ (domMeas d Ω)) := {q | ∀ᵐ x ∂domMeas d Ω, q x ∈ Icc c₀ c₁}

/-- $L^2(\Omega)$ counterpart of the admissible potential set (`\eqref{eqnK}`). -/
def admissiblePotentialL2Set {d : ℕ} (Ω : Opens (Euc d)) (c₀ c₁ : ℝ) :
    Set (Lp ℝ 2 (domMeas d Ω)) := {q | ∀ᵐ x ∂domMeas d Ω, q x ∈ Icc c₀ c₁}

variable {d : ℕ} {Ω : Opens (Euc d)}

@[simp, grind =]
theorem mem_admissiblePotentialSet_iff {c₀ c₁ : ℝ} {q : Lp ℝ ∞ (domMeas d Ω)} :
    q ∈ admissiblePotentialSet Ω c₀ c₁ ↔ ∀ᵐ x ∂domMeas d Ω, c₀ ≤ q x ∧ q x ≤ c₁ := by
  unfold admissiblePotentialSet; rfl

@[simp, grind =]
theorem mem_admissiblePotentialL2Set_iff {c₀ c₁ : ℝ} {q : Lp ℝ 2 (domMeas d Ω)} :
    q ∈ admissiblePotentialL2Set Ω c₀ c₁ ↔ ∀ᵐ x ∂domMeas d Ω, c₀ ≤ q x ∧ q x ≤ c₁ := by
  unfold admissiblePotentialL2Set; rfl

/-- Canonical inclusion $L^\infty(\Omega) \hookrightarrow L^2(\Omega)$ on bounded $\Omega$. -/
def admissiblePotentialToL2 (hΩ : IsBounded (domSet d Ω)) (q : Lp ℝ ∞ (domMeas d Ω)) :
    Lp ℝ 2 (domMeas d Ω) :=
  let _ : IsFiniteMeasure (domMeas d Ω) := isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  ((Lp.memLp q).mono_exponent le_top).toLp (⇑q)

theorem admissiblePotentialToL2_ae_eq (hΩ : IsBounded (domSet d Ω)) (q : Lp ℝ ∞ (domMeas d Ω)) :
    ⇑(admissiblePotentialToL2 hΩ q) =ᵐ[domMeas d Ω] ⇑q :=
  let _ : IsFiniteMeasure (domMeas d Ω) := isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  ((Lp.memLp q).mono_exponent le_top).coeFn_toLp

theorem admissiblePotentialToL2_mem_admissiblePotentialL2Set (hΩ : IsBounded (domSet d Ω))
    {c₀ c₁ : ℝ} {q : Lp ℝ ∞ (domMeas d Ω)} (hq : q ∈ admissiblePotentialSet Ω c₀ c₁) :
    admissiblePotentialToL2 hΩ q ∈ admissiblePotentialL2Set Ω c₀ c₁ := by
  rw [mem_admissiblePotentialL2Set_iff]
  filter_upwards [mem_admissiblePotentialSet_iff.1 hq, admissiblePotentialToL2_ae_eq hΩ q]
    with x hx hxq; rwa [hxq]

theorem norm_admissiblePotentialToL2_le (hΩ : IsBounded (domSet d Ω))
    (q : Lp ℝ ∞ (domMeas d Ω)) :
    ‖admissiblePotentialToL2 hΩ q‖ ≤ Real.sqrt (volume.real (domSet d Ω)) * ‖q‖ := by
  have _ : IsFiniteMeasure (domMeas d Ω) := isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hb := Lp.norm_le_of_ae_bound (f := admissiblePotentialToL2 hΩ q) (norm_nonneg q) (by
    filter_upwards [admissiblePotentialToL2_ae_eq hΩ q, Lp.ae_norm_le_norm_top q] with x h1 h2
    rwa [h1])
  have hm : (measureUnivNNReal (domMeas d Ω) : ℝ) ^ (ENNReal.toReal 2)⁻¹ =
      Real.sqrt (volume.real (domSet d Ω)) := by
    rw [measureUnivNNReal, Measure.restrict_apply_univ, ENNReal.coe_toNNReal_eq_toReal,
      ← measureReal_def, ENNReal.toReal_ofNat, ← one_div, Real.sqrt_eq_rpow]
  rwa [hm] at hb

/-- Pointwise clamping retraction $t \mapsto \max(c_0, \min(c_1, t))$ onto $[c_0, c_1]$. -/
def clampFun (c₀ c₁ t : ℝ) : ℝ := max c₀ (min c₁ t)

theorem clampFun_mem_Icc {c₀ c₁ : ℝ} (hc : c₀ ≤ c₁) (t : ℝ) : clampFun c₀ c₁ t ∈ Icc c₀ c₁ :=
  ⟨le_max_left c₀ _, max_le hc (min_le_left c₁ t)⟩

theorem clampFun_eq_self {c₀ c₁ t : ℝ} (ht : t ∈ Icc c₀ c₁) : clampFun c₀ c₁ t = t := by
  unfold clampFun; rw [min_eq_right ht.2, max_eq_right ht.1]

theorem abs_clampFun_le (c₀ c₁ t : ℝ) : |clampFun c₀ c₁ t| ≤ max |c₀| |c₁| := by
  unfold clampFun; rw [abs_le]
  exact ⟨by linarith [neg_abs_le c₀, le_max_left |c₀| |c₁|, le_max_left c₀ (min c₁ t)],
    max_le (by linarith [le_abs_self c₀, le_max_left |c₀| |c₁|])
      ((min_le_left c₁ t).trans (by linarith [le_abs_self c₁, le_max_right |c₀| |c₁|]))⟩

theorem abs_clampFun_le_of_nonneg {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁) (t : ℝ) :
    |clampFun c₀ c₁ t| ≤ c₁ :=
  (abs_of_nonneg (hc₀.trans (clampFun_mem_Icc hc t).1)).symm ▸ (clampFun_mem_Icc hc t).2

theorem abs_clampFun_sub_le (c₀ c₁ s t : ℝ) :
    |clampFun c₀ c₁ s - clampFun c₀ c₁ t| ≤ |s - t| := by
  unfold clampFun
  calc |max c₀ (min c₁ s) - max c₀ (min c₁ t)|
      ≤ max |c₀ - c₀| |min c₁ s - min c₁ t| := abs_max_sub_max_le_max _ _ _ _
    _ = |min c₁ s - min c₁ t| := by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    _ ≤ max |c₁ - c₁| |s - t| := abs_min_sub_min_le_max _ _ _ _
    _ = |s - t| := by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

theorem lipschitzWith_clampFun (c₀ c₁ : ℝ) : LipschitzWith 1 (clampFun c₀ c₁) :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using abs_clampFun_sub_le c₀ c₁ s t

theorem aestronglyMeasurable_clampFun_comp (c₀ c₁ : ℝ) (q : Lp ℝ 2 (domMeas d Ω)) :
    AEStronglyMeasurable (fun x ↦ clampFun c₀ c₁ (q x)) (domMeas d Ω) :=
  (lipschitzWith_clampFun c₀ c₁).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable q)

theorem memLp_clampFun_comp (hΩ : IsBounded (domSet d Ω)) (c₀ c₁ : ℝ)
    (q : Lp ℝ 2 (domMeas d Ω)) : MemLp (fun x ↦ clampFun c₀ c₁ (q x)) 2 (domMeas d Ω) := by
  have _ : IsFiniteMeasure (domMeas d Ω) := isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  exact MemLp.of_bound (aestronglyMeasurable_clampFun_comp c₀ c₁ q) (max |c₀| |c₁|)
    (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using abs_clampFun_le c₀ c₁ (q x))

/-- Clamping retraction on $L^2(\Omega)$ onto `admissiblePotentialL2Set Ω c₀ c₁`. -/
def clampPotentialL2 (hΩ : IsBounded (domSet d Ω)) (c₀ c₁ : ℝ) (q : Lp ℝ 2 (domMeas d Ω)) :
    Lp ℝ 2 (domMeas d Ω) :=
  (memLp_clampFun_comp hΩ c₀ c₁ q).toLp (fun x ↦ clampFun c₀ c₁ (q x))

theorem coeFn_clampPotentialL2 (hΩ : IsBounded (domSet d Ω)) (c₀ c₁ : ℝ)
    (q : Lp ℝ 2 (domMeas d Ω)) :
    ⇑(clampPotentialL2 hΩ c₀ c₁ q) =ᵐ[domMeas d Ω] fun x ↦ clampFun c₀ c₁ (q x) :=
  (memLp_clampFun_comp hΩ c₀ c₁ q).coeFn_toLp

theorem clampPotentialL2_mem_admissiblePotentialL2Set (hΩ : IsBounded (domSet d Ω)) {c₀ c₁ : ℝ}
    (hc : c₀ ≤ c₁) (q : Lp ℝ 2 (domMeas d Ω)) :
    clampPotentialL2 hΩ c₀ c₁ q ∈ admissiblePotentialL2Set Ω c₀ c₁ := by
  rw [mem_admissiblePotentialL2Set_iff]
  filter_upwards [coeFn_clampPotentialL2 hΩ c₀ c₁ q] with x hx
  rw [hx]; exact clampFun_mem_Icc hc (q x)

theorem clampPotentialL2_eq_self (hΩ : IsBounded (domSet d Ω)) {c₀ c₁ : ℝ}
    {q : Lp ℝ 2 (domMeas d Ω)} (hq : q ∈ admissiblePotentialL2Set Ω c₀ c₁) :
    clampPotentialL2 hΩ c₀ c₁ q = q := by
  refine Lp.ext ?_
  filter_upwards [coeFn_clampPotentialL2 hΩ c₀ c₁ q, mem_admissiblePotentialL2Set_iff.1 hq]
    with x hx hxq; rw [hx, clampFun_eq_self hxq]

theorem lipschitzWith_clampPotentialL2 (hΩ : IsBounded (domSet d Ω)) (c₀ c₁ : ℝ) :
    LipschitzWith 1 (clampPotentialL2 hΩ c₀ c₁) :=
  LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      (Lp.norm_le_norm_of_ae_le <| by
        filter_upwards [Lp.coeFn_sub (clampPotentialL2 hΩ c₀ c₁ q₁)
          (clampPotentialL2 hΩ c₀ c₁ q₂), coeFn_clampPotentialL2 hΩ c₀ c₁ q₁,
          coeFn_clampPotentialL2 hΩ c₀ c₁ q₂, Lp.coeFn_sub q₁ q₂] with x hs hc1 hc2 hqs
        rw [hs, Pi.sub_apply, hc1, hc2, hqs, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs]
        exact abs_clampFun_sub_le c₀ c₁ (q₁ x) (q₂ x))

private lemma abs_le_of_continuousOn_of_ae_abs_le {g : Euc d → ℝ} (hg : ContinuousOn g Ω)
    {x : Euc d} (hx : x ∈ domSet d Ω) {M : ℝ} (hae : ∀ᵐ y ∂domMeas d Ω, |g y| ≤ M) :
    |g x| ≤ M := by
  by_contra! hlt
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_ball.mem_iff.1
    (Filter.inter_mem ((hg.continuousAt (Ω.isOpen.mem_nhds hx)).abs.preimage_mem_nhds
      (Ioi_mem_nhds hlt)) (Ω.isOpen.mem_nhds hx))
  have hsub : Metric.ball x ε ⊆ domSet d Ω := hball.trans inter_subset_right
  have hpos : 0 < (domMeas d Ω) (Metric.ball x ε) := by
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.2 hsub]
    exact Metric.measure_ball_pos volume x hε
  rw [ae_iff] at hae
  exact hpos.ne' (measure_mono_null (fun y hy ↦ not_le.2 (hball hy).1) hae)

end AdmissiblePotentials

/-! ### 2. Weak Dirichlet Solution (`\eqref{eqn1.1}`) and Uniform `H¹₀` Energy Bounds -/

section EllipticWeakSolution

variable {n : ℕ} {Ω : Opens (Euc (n + 1))}

/-- Positive enclosing ball radius around `0` for a bounded open domain $\Omega$. -/
def ellipticBallRadius (hΩ : IsBounded (domSet (n + 1) Ω)) : ℝ :=
  Classical.choose (hΩ.subset_ball_lt 0 0)

theorem subset_ball_ellipticBallRadius (hΩ : IsBounded (domSet (n + 1) Ω)) :
    domSet (n + 1) Ω ⊆ Metric.ball 0 (ellipticBallRadius hΩ) :=
  (Classical.choose_spec (hΩ.subset_ball_lt 0 0)).2

/-- Uniform $H^1_0(\Omega)$ coercivity constant depending only on $\Omega$. -/
def ellipticCoercivityConst (hΩ : IsBounded (domSet (n + 1) Ω)) : ℝ :=
  1 / (2 * ((2 * ellipticBallRadius hΩ) ^ 2 + 1))

theorem ellipticCoercivityConst_pos (hΩ : IsBounded (domSet (n + 1) Ω)) :
    0 < ellipticCoercivityConst hΩ := by
  rw [ellipticCoercivityConst]; positivity

private lemma ae_energyFormH1_congr {c₁ c₂ : Euc (n + 1) → ℝ}
    (hc : c₁ =ᵐ[domMeas (n + 1) Ω] c₂) (u v : W1p volume Ω 2) :
    energyFormH1 (fun _ ↦ 1) 0 c₁ u v = energyFormH1 (fun _ ↦ 1) 0 c₂ u v := by
  rw [energyFormH1_def, energyFormH1_def]
  refine integral_congr_ae ?_; filter_upwards [hc] with x hx; rw [hx]

private lemma isWeakSolutionDirichlet_congr_ae {c₁ c₂ : Euc (n + 1) → ℝ}
    (hc : c₁ =ᵐ[domMeas (n + 1) Ω] c₂) (f : Lp ℝ 2 (domMeas (n + 1) Ω))
    (u : W1p0 volume Ω 2) :
    IsWeakSolutionDirichlet (fun _ ↦ 1) 0 c₁ f u ↔
      IsWeakSolutionDirichlet (fun _ ↦ 1) 0 c₂ f u := by
  rw [isWeakSolutionDirichlet_iff, isWeakSolutionDirichlet_iff]
  exact forall_congr' fun v ↦ by rw [ae_energyFormH1_congr hc]

private abbrev clampNonneg {E : Type*} (gamma : ℝ) (qFun : E → ℝ) (x : E) : ℝ :=
  clampFun 0 (max gamma 0) (qFun x)

private lemma clampNonneg_spec {qFun : Euc (n + 1) → ℝ}
    (hq : AEStronglyMeasurable qFun (domMeas (n + 1) Ω)) {gamma : ℝ}
    (hb : ∀ᵐ x ∂domMeas (n + 1) Ω, qFun x ∈ Icc 0 gamma) :
    AEStronglyMeasurable (clampNonneg gamma qFun) (domMeas (n + 1) Ω) ∧
      qFun =ᵐ[domMeas (n + 1) Ω] clampNonneg gamma qFun ∧
      (∀ x, ‖clampNonneg gamma qFun x‖ ≤ max gamma 0) ∧
      (∀ x, 0 ≤ clampNonneg gamma qFun x) :=
  ⟨(lipschitzWith_clampFun 0 (max gamma 0)).continuous.comp_aestronglyMeasurable hq,
    hb.mono fun _ hx ↦ (clampFun_eq_self ⟨hx.1, hx.2.trans (le_max_left gamma 0)⟩).symm,
    fun x ↦ by simpa only [Real.norm_eq_abs] using
      abs_clampFun_le_of_nonneg le_rfl (le_max_right gamma 0) (qFun x),
    fun x ↦ (clampFun_mem_Icc (le_max_right gamma 0) (qFun x)).1⟩

private lemma mul_norm_sq_le_energyFormH1_ball {z : Euc (n + 1)} {R : ℝ}
    (hball : domSet (n + 1) Ω ⊆ Metric.ball z R) {c : Euc (n + 1) → ℝ}
    (hc : AEStronglyMeasurable c (domMeas (n + 1) Ω)) {gamma : ℝ} (hnb : ∀ x, ‖c x‖ ≤ gamma)
    (hnn : ∀ x, 0 ≤ c x) (w : W1p0 volume Ω 2) :
    1 / (2 * ((2 * R) ^ 2 + 1)) * ‖w‖ ^ 2 ≤
      energyFormH1 (fun _ ↦ 1) 0 c (w : W1p volume Ω 2) (w : W1p volume Ω 2) := by
  have hlow := UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_subset_ball
    (uniformlyEllipticOn_const_one_one (domSet (n + 1) Ω)) (b := 0) aestronglyMeasurable_const
    aestronglyMeasurable_const hc (beta := 0) (fun _ _ ↦ by simp) (gamma := gamma)
    (fun x _ ↦ hnb x) (fun x _ ↦ hnn x) hball w.2
  rw [Submodule.norm_coe] at hlow
  simpa only [one_pow, zero_pow two_ne_zero, zero_mul, sub_zero, mul_one] using hlow

theorem ellipticCoercivityConst_mul_norm_sq_le (hΩ : IsBounded (domSet (n + 1) Ω))
    {qFun : Euc (n + 1) → ℝ} (hq_meas : AEStronglyMeasurable qFun (domMeas (n + 1) Ω))
    {gamma : ℝ} (hq_bound : ∀ᵐ x ∂domMeas (n + 1) Ω, qFun x ∈ Icc 0 gamma)
    (w : W1p0 volume Ω 2) :
    ellipticCoercivityConst hΩ * ‖w‖ ^ 2 ≤
      energyFormH1 (fun _ ↦ 1) 0 qFun (w : W1p volume Ω 2) (w : W1p volume Ω 2) := by
  obtain ⟨hm, hae, hnb, hnn⟩ := clampNonneg_spec hq_meas hq_bound
  rw [ae_energyFormH1_congr hae]
  exact mul_norm_sq_le_energyFormH1_ball (subset_ball_ellipticBallRadius hΩ) hm hnb hnn w

/-- **Existence and uniqueness of weak Dirichlet solutions (`\eqref{eqn1.1}`)** for
$-\Delta u + q u = f$ on bounded open $\Omega \subset \mathbb{R}^{n+1}$. -/
theorem existsUnique_ellipticWeakSolution (hΩ : IsBounded (domSet (n + 1) Ω))
    {qFun : Euc (n + 1) → ℝ} (hq_meas : AEStronglyMeasurable qFun (domMeas (n + 1) Ω))
    {gamma : ℝ} (hq_bound : ∀ᵐ x ∂domMeas (n + 1) Ω, qFun x ∈ Icc 0 gamma)
    (f : Lp ℝ 2 (domMeas (n + 1) Ω)) :
    ∃! u : W1p0 volume Ω 2, IsWeakSolutionDirichlet (fun _ ↦ 1) 0 qFun f u := by
  obtain ⟨hm, hae, hnb, hnn⟩ := clampNonneg_spec hq_meas hq_bound
  have hex := UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball
    (uniformlyEllipticOn_const_one_one (domSet (n + 1) Ω)) (b := 0) aestronglyMeasurable_const
    aestronglyMeasurable_const hm (beta := 0) (fun _ _ ↦ by simp) (gamma := max gamma 0)
    (fun x _ ↦ hnb x) (fun x _ ↦ hnn x) (subset_ball_ellipticBallRadius hΩ) (by simp) f
  simpa only [← isWeakSolutionDirichlet_congr_ae hae f] using hex

/-- Canonical weak Dirichlet solution $u \in H^1_0(\Omega)$ of $-\Delta u + q u = f$
(`\eqref{eqn1.1}`). -/
def ellipticWeakSolution (hΩ : IsBounded (domSet (n + 1) Ω)) {qFun : Euc (n + 1) → ℝ}
    (hq_meas : AEStronglyMeasurable qFun (domMeas (n + 1) Ω)) {gamma : ℝ}
    (hq_bound : ∀ᵐ x ∂domMeas (n + 1) Ω, qFun x ∈ Icc 0 gamma)
    (f : Lp ℝ 2 (domMeas (n + 1) Ω)) : W1p0 volume Ω 2 :=
  Classical.choose (existsUnique_ellipticWeakSolution hΩ hq_meas hq_bound f).exists

theorem ellipticWeakSolution_isWeakSolutionDirichlet (hΩ : IsBounded (domSet (n + 1) Ω))
    {qFun : Euc (n + 1) → ℝ} (hq_meas : AEStronglyMeasurable qFun (domMeas (n + 1) Ω))
    {gamma : ℝ} (hq_bound : ∀ᵐ x ∂domMeas (n + 1) Ω, qFun x ∈ Icc 0 gamma)
    (f : Lp ℝ 2 (domMeas (n + 1) Ω)) :
    IsWeakSolutionDirichlet (fun _ ↦ 1) 0 qFun f (ellipticWeakSolution hΩ hq_meas hq_bound f) :=
  Classical.choose_spec (existsUnique_ellipticWeakSolution hΩ hq_meas hq_bound f).exists

theorem ellipticWeakSolution_unique (hΩ : IsBounded (domSet (n + 1) Ω)) {qFun : Euc (n + 1) → ℝ}
    (hq_meas : AEStronglyMeasurable qFun (domMeas (n + 1) Ω)) {gamma : ℝ}
    (hq_bound : ∀ᵐ x ∂domMeas (n + 1) Ω, qFun x ∈ Icc 0 gamma)
    {f : Lp ℝ 2 (domMeas (n + 1) Ω)} {u : W1p0 volume Ω 2}
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 qFun f u) :
    u = ellipticWeakSolution hΩ hq_meas hq_bound f :=
  (existsUnique_ellipticWeakSolution hΩ hq_meas hq_bound f).unique hu
    (ellipticWeakSolution_isWeakSolutionDirichlet hΩ hq_meas hq_bound f)

/-- Uniform $H^1_0(\Omega)$ energy bound `‖u‖ ≤ ‖f‖ / C_coer`, independent of $q \ge 0$. -/
theorem norm_ellipticWeakSolution_le (hΩ : IsBounded (domSet (n + 1) Ω))
    {qFun : Euc (n + 1) → ℝ} (hq_meas : AEStronglyMeasurable qFun (domMeas (n + 1) Ω))
    {gamma : ℝ} (hq_bound : ∀ᵐ x ∂domMeas (n + 1) Ω, qFun x ∈ Icc 0 gamma)
    (f : Lp ℝ 2 (domMeas (n + 1) Ω)) :
    ‖ellipticWeakSolution hΩ hq_meas hq_bound f‖ ≤ ‖f‖ / ellipticCoercivityConst hΩ :=
  norm_le_of_isWeakSolutionDirichlet (ellipticCoercivityConst_pos hΩ)
    (ellipticCoercivityConst_mul_norm_sq_le hΩ hq_meas hq_bound)
    (ellipticWeakSolution_isWeakSolutionDirichlet hΩ hq_meas hq_bound f)

/-- Weak Dirichlet solution map on $L^2(\Omega)$ via pointwise clamping to $[c_0, c_1]$. -/
def ellipticWeakSolutionL2 (hΩ : IsBounded (domSet (n + 1) Ω)) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀)
    (hc : c₀ ≤ c₁) (f q : Lp ℝ 2 (domMeas (n + 1) Ω)) : W1p0 volume Ω 2 :=
  ellipticWeakSolution hΩ (aestronglyMeasurable_clampFun_comp c₀ c₁ q)
    (ae_of_all _ fun x ↦ ⟨hc₀.trans (clampFun_mem_Icc hc (q x)).1,
      (clampFun_mem_Icc hc (q x)).2⟩) f

theorem ellipticWeakSolutionL2_isWeakSolutionDirichlet_clamp
    (hΩ : IsBounded (domSet (n + 1) Ω)) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁)
    (f q : Lp ℝ 2 (domMeas (n + 1) Ω)) :
    IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun x ↦ clampFun c₀ c₁ (q x)) f
      (ellipticWeakSolutionL2 hΩ hc₀ hc f q) :=
  ellipticWeakSolution_isWeakSolutionDirichlet hΩ _ _ f

theorem ellipticWeakSolutionL2_isWeakSolutionDirichlet (hΩ : IsBounded (domSet (n + 1) Ω))
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁) (f : Lp ℝ 2 (domMeas (n + 1) Ω))
    {q : Lp ℝ 2 (domMeas (n + 1) Ω)} (hq : q ∈ admissiblePotentialL2Set Ω c₀ c₁) :
    IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (⇑q) f (ellipticWeakSolutionL2 hΩ hc₀ hc f q) :=
  (isWeakSolutionDirichlet_congr_ae
    ((mem_admissiblePotentialL2Set_iff.1 hq).mono fun _ hx ↦ clampFun_eq_self hx) f _).1
    (ellipticWeakSolutionL2_isWeakSolutionDirichlet_clamp hΩ hc₀ hc f q)

theorem ellipticWeakSolutionL2_eq_of_mem_admissiblePotentialSet
    (hΩ : IsBounded (domSet (n + 1) Ω)) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁)
    (f : Lp ℝ 2 (domMeas (n + 1) Ω)) {q : Lp ℝ ∞ (domMeas (n + 1) Ω)}
    (hq : q ∈ admissiblePotentialSet Ω c₀ c₁) :
    IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (⇑q) f
      (ellipticWeakSolutionL2 hΩ hc₀ hc f (admissiblePotentialToL2 hΩ q)) :=
  (isWeakSolutionDirichlet_congr_ae (admissiblePotentialToL2_ae_eq hΩ q) f _).1
    (ellipticWeakSolutionL2_isWeakSolutionDirichlet hΩ hc₀ hc f
      (admissiblePotentialToL2_mem_admissiblePotentialL2Set hΩ hq))

theorem norm_ellipticWeakSolutionL2_le (hΩ : IsBounded (domSet (n + 1) Ω)) {c₀ c₁ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁) (f q : Lp ℝ 2 (domMeas (n + 1) Ω)) :
    ‖ellipticWeakSolutionL2 hΩ hc₀ hc f q‖ ≤ ‖f‖ / ellipticCoercivityConst hΩ :=
  norm_ellipticWeakSolution_le hΩ _ _ f

end EllipticWeakSolution

/-! ### 3. Uniform `L∞` Bound, Continuous Precise Representative, and `L² → H¹₀` Stability -/

section UniformBoundsAndStability

/-- **Uniform $L^\infty(\Omega)$ bound** (`d = n + 1 ≤ 3`) on `ellipticWeakSolution`,
independent of the potential $q \ge 0$. -/
theorem exists_ae_abs_value_ellipticWeakSolution_le {n : ℕ} (hn : n + 1 < 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Opens (Euc (n + 1))} (hΩ : IsBounded (domSet (n + 1) Ω))
      {qFun : Euc (n + 1) → ℝ} (hq_meas : AEStronglyMeasurable qFun (domMeas (n + 1) Ω))
      {gamma : ℝ} (hq_bound : ∀ᵐ x ∂domMeas (n + 1) Ω, qFun x ∈ Icc 0 gamma)
      (f : Lp ℝ 2 (domMeas (n + 1) Ω)), ∀ᵐ x ∂domMeas (n + 1) Ω,
        |W1p.value (ellipticWeakSolution hΩ hq_meas hq_bound f : W1p volume Ω 2) x| ≤
          C * ‖f‖ * volume.real (domSet (n + 1) Ω) ^ (2 / ((n + 1 : ℕ) : ℝ) - (2 : ℝ)⁻¹) := by
  have hrn : (Fintype.card (Fin (n + 1)) : ℝ) < 2 * ((2 : ℝ≥0) : ℝ) := by
    rw [Fintype.card_fin]; norm_num; exact_mod_cast hn
  obtain ⟨C, hC, hbound⟩ :=
    exists_ae_abs_value_le_mul_div_mul_rpow (mu := volume) (by norm_num) hrn
  refine ⟨C, hC, fun {Ω} hΩ {qFun} hq_meas {gamma} hq_bound f ↦ ?_⟩
  obtain ⟨hm, hae, hnb, hnn⟩ := clampNonneg_spec hq_meas hq_bound
  have hu := (isWeakSolutionDirichlet_iff f _).1 ((isWeakSolutionDirichlet_congr_ae hae f _).1
    (ellipticWeakSolution_isWeakSolutionDirichlet hΩ hq_meas hq_bound f))
  have hres := hbound (Omega := Ω) (a := fun _ ↦ 1) (c := clampNonneg gamma qFun) (lam := 1)
    (Lam := 1) (gamma := max gamma 0) (f := ⇑f) hΩ.measure_lt_top.ne
    (uniformlyEllipticOn_const_one_one (domSet (n + 1) Ω)) aestronglyMeasurable_const hm
    (fun x _ ↦ hnb x) (fun x _ ↦ hnn x) (Lp.memLp f) hu
  simpa only [Fintype.card_fin, NNReal.coe_ofNat, ENNReal.coe_ofNat, ← Lp.norm_def,
    div_one] using hres

variable {n : ℕ} {Ω : Opens (Euc (n + 1))}

theorem exists_uniform_linfty_bound_ellipticWeakSolutionL2 (hn : n + 1 < 4)
    (hΩ : IsBounded (domSet (n + 1) Ω)) (f : Lp ℝ 2 (domMeas (n + 1) Ω)) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁)
      (q : Lp ℝ 2 (domMeas (n + 1) Ω)), ∀ᵐ x ∂domMeas (n + 1) Ω,
        |W1p.value (ellipticWeakSolutionL2 hΩ hc₀ hc f q : W1p volume Ω 2) x| ≤ U := by
  obtain ⟨C, hC, hbound⟩ := exists_ae_abs_value_ellipticWeakSolution_le hn
  exact ⟨C * ‖f‖ * volume.real (domSet (n + 1) Ω) ^ (2 / ((n + 1 : ℕ) : ℝ) - (2 : ℝ)⁻¹),
    by positivity, fun hc₀ hc q ↦ hbound hΩ _ _ f⟩

private lemma memLp_energyIntegrand_one_zero {c : Euc (n + 1) → ℝ}
    (hc : AEStronglyMeasurable c (domMeas (n + 1) Ω)) {gamma : ℝ} (hnb : ∀ x, ‖c x‖ ≤ gamma) :
    MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) x)
      ((0 : Euc (n + 1) → Euc (n + 1)) x) (c x)) ⊤ (domMeas (n + 1) Ω) :=
  let h1 := uniformlyEllipticOn_const_one_one (n := Fin (n + 1)) (domSet (n + 1) Ω)
  memLp_energyIntegrand_of_bounds (mu := volume) (Omega := Ω) (beta := 0) (gamma := gamma)
    h1.upper_nonneg aestronglyMeasurable_const aestronglyMeasurable_const hc
    (fun _x hx η ξ ↦ h1.upper_bound hx η ξ) (fun _ _ ↦ by simp) (fun x _ ↦ hnb x)

/-- Continuity of `preciseRepresentative` of `ellipticWeakSolution` on $\Omega$ ($d \le 3$). -/
theorem continuousOn_preciseRepresentative_ellipticWeakSolution (hn : n + 1 < 4)
    (hΩ : IsBounded (domSet (n + 1) Ω)) {qFun : Euc (n + 1) → ℝ}
    (hq_meas : AEStronglyMeasurable qFun (domMeas (n + 1) Ω)) {gamma : ℝ}
    (hq_bound : ∀ᵐ x ∂domMeas (n + 1) Ω, qFun x ∈ Icc 0 gamma)
    (f : Lp ℝ 2 (domMeas (n + 1) Ω)) :
    ContinuousOn (preciseRepresentative volume
      (W1p.value (ellipticWeakSolution hΩ hq_meas hq_bound f : W1p volume Ω 2))) Ω := by
  obtain ⟨hm, hae, hnb, _⟩ := clampNonneg_spec hq_meas hq_bound
  have hu := (isWeakSolutionDirichlet_congr_ae hae f _).1
    (ellipticWeakSolution_isWeakSolutionDirichlet hΩ hq_meas hq_bound f)
  have ha := memLp_energyIntegrand_one_zero (Ω := Ω) (c := 0) aestronglyMeasurable_const
    (gamma := 0) (fun _ ↦ by simp)
  have hb : MemLp (0 : Euc (n + 1) → Euc (n + 1)) ⊤ (domMeas (n + 1) Ω) := MemLp.zero
  have hmc : MemLp (clampNonneg gamma qFun) ⊤ (domMeas (n + 1) Ω) :=
    memLp_top_of_bound hm (max gamma 0) (ae_of_all _ hnb)
  obtain ⟨g, hg⟩ := exists_forcing_energyFormH1_principal_eq
    (a := fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) (b := 0)
    (c := clampNonneg gamma qFun) ha hb hmc ((isWeakSolutionDirichlet_iff f _).1 hu)
  have hg_K : ∀ K, IsCompact K → K ⊆ domSet (n + 1) Ω →
      MemLp (⇑g) (2 : ℝ≥0) (volume.restrict K) := fun K _ hK ↦
    (Lp.memLp g).mono_measure (Measure.restrict_mono hK le_rfl)
  have hg_test : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun _ ↦ 1) 0 0
      (ellipticWeakSolution hΩ hq_meas hq_bound f : W1p volume Ω 2)
      (W1p.ofTestFunctionₗ volume Ω 2 φ) = ∫ x in Ω, g x * φ x := fun φ ↦ by
    refine (hg ⟨W1p.ofTestFunctionₗ volume Ω 2 φ,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩).trans (integral_congr_ae ?_)
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ]
      with x hx; rw [hx]
  have hrn : (Fintype.card (Fin (n + 1)) : ℝ) < 2 * ((2 : ℝ≥0) : ℝ) := by
    rw [Fintype.card_fin]; norm_num; exact_mod_cast hn
  exact continuousOn_preciseRepresentative_of_forall_memLp (mu := volume) (r := 2)
    (Omega := Ω) (a := fun _ ↦ 1) (f := ⇑g)
    (u := (ellipticWeakSolution hΩ hq_meas hq_bound f : W1p volume Ω 2)) le_rfl hrn
    (uniformlyEllipticOn_const_one_one (domSet (n + 1) Ω)) aestronglyMeasurable_const hg_K
    hg_test

theorem continuousOn_preciseRepresentative_ellipticWeakSolutionL2 (hn : n + 1 < 4)
    (hΩ : IsBounded (domSet (n + 1) Ω)) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁)
    (f q : Lp ℝ 2 (domMeas (n + 1) Ω)) :
    ContinuousOn (preciseRepresentative volume
      (W1p.value (ellipticWeakSolutionL2 hΩ hc₀ hc f q : W1p volume Ω 2))) Ω :=
  continuousOn_preciseRepresentative_ellipticWeakSolution hn hΩ _ _ f

private lemma energyFormH1_one_zero_sub {c₁ c₂ : Euc (n + 1) → ℝ}
    (hc₁ : MemLp (fun x ↦ energyIntegrand
      ((fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) x)
      ((0 : Euc (n + 1) → Euc (n + 1)) x) (c₁ x)) ⊤ (domMeas (n + 1) Ω))
    (hc₂ : MemLp (fun x ↦ energyIntegrand
      ((fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) x)
      ((0 : Euc (n + 1) → Euc (n + 1)) x) (c₂ x)) ⊤ (domMeas (n + 1) Ω))
    (u v : W1p volume Ω 2) :
    energyFormH1 (fun _ ↦ 1) 0 c₁ u v - energyFormH1 (fun _ ↦ 1) 0 c₂ u v =
      ∫ x in Ω, (c₁ x - c₂ x) * W1p.value u x * W1p.value v x := by
  rw [energyFormH1_def, energyFormH1_def,
    ← integral_sub (integrable_energyIntegrand_jetField hc₁ u v)
      (integrable_energyIntegrand_jetField hc₂ u v)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.zero_apply, energyIntegrand_apply, jetField_apply, massForm_apply]; ring

private lemma memLp_clampFun_diff_mul {c₀ c₁ U : ℝ} (hU : 0 ≤ U)
    {q₁ q₂ v : Lp ℝ 2 (domMeas (n + 1) Ω)} (hU_bound : ∀ᵐ x ∂domMeas (n + 1) Ω, |v x| ≤ U) :
    ∃ hm : MemLp (fun y ↦ (clampFun c₀ c₁ (q₂ y) - clampFun c₀ c₁ (q₁ y)) * v y) 2
        (domMeas (n + 1) Ω), ‖hm.toLp _‖ ≤ U * ‖q₁ - q₂‖ := by
  have hpt : ∀ᵐ y ∂domMeas (n + 1) Ω,
      ‖(clampFun c₀ c₁ (q₂ y) - clampFun c₀ c₁ (q₁ y)) * v y‖ ≤ U * ‖(q₁ - q₂) y‖ := by
    filter_upwards [hU_bound, Lp.coeFn_sub q₁ q₂] with y hyv hqs
    rw [hqs, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hcl : |clampFun c₀ c₁ (q₂ y) - clampFun c₀ c₁ (q₁ y)| ≤ |q₁ y - q₂ y| := by
      rw [abs_sub_comm]; exact abs_clampFun_sub_le _ _ _ _
    exact (mul_le_mul hcl hyv (abs_nonneg _) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hm : MemLp (fun y ↦ (clampFun c₀ c₁ (q₂ y) - clampFun c₀ c₁ (q₁ y)) * v y) 2
      (domMeas (n + 1) Ω) :=
    MemLp.of_le_mul (Lp.memLp (q₁ - q₂))
      (((aestronglyMeasurable_clampFun_comp c₀ c₁ q₂).sub
        (aestronglyMeasurable_clampFun_comp c₀ c₁ q₁)).mul (Lp.aestronglyMeasurable v)) hpt
  refine ⟨hm, ?_⟩
  refine (Lp.norm_le_norm_of_ae_le (f := hm.toLp _) (g := U • (q₁ - q₂)) ?_).trans_eq ?_
  · filter_upwards [hm.coeFn_toLp, hpt, Lp.coeFn_smul U (q₁ - q₂)] with y hy1 hy2 hsm
    rw [hy1, hsm, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hU]
    exact hy2
  · rw [norm_smul, Real.norm_of_nonneg hU]

private lemma clamp_weakSol_energy_diff_le {c₀ c₁ U : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁)
    (hU : 0 ≤ U) {f q₁ q₂ : Lp ℝ 2 (domMeas (n + 1) Ω)} {u₁ u₂ w : W1p volume Ω 2}
    (hw : w = u₁ - u₂)
    (hw₁ : energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ clampFun c₀ c₁ (q₁ x)) u₁ w =
      ∫ x in Ω, f x * W1p.value w x)
    (hw₂ : energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ clampFun c₀ c₁ (q₂ x)) u₂ w =
      ∫ x in Ω, f x * W1p.value w x)
    (hU_bound : ∀ᵐ x ∂domMeas (n + 1) Ω, |W1p.value u₂ x| ≤ U) :
    energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ clampFun c₀ c₁ (q₁ x)) w w ≤
      U * ‖q₁ - q₂‖ * ‖W1p.value w‖ := by
  have hc₁ := memLp_energyIntegrand_one_zero (aestronglyMeasurable_clampFun_comp c₀ c₁ q₁)
    fun x ↦ by simpa only [Real.norm_eq_abs] using abs_clampFun_le_of_nonneg hc₀ hc (q₁ x)
  have hc₂ := memLp_energyIntegrand_one_zero (aestronglyMeasurable_clampFun_comp c₀ c₁ q₂)
    fun x ↦ by simpa only [Real.norm_eq_abs] using abs_clampFun_le_of_nonneg hc₀ hc (q₂ x)
  have hsub_u : energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ clampFun c₀ c₁ (q₁ x)) w w =
      ∫ x in Ω, (clampFun c₀ c₁ (q₂ x) - clampFun c₀ c₁ (q₁ x)) *
        W1p.value u₂ x * W1p.value w x := by
    have hleft := energyFormH1_sub_left hc₁ u₁ w u₂
    have hdiff := energyFormH1_one_zero_sub hc₂ hc₁ u₂ w
    rw [← hw] at hleft; linarith
  obtain ⟨hm, hm_norm⟩ := memLp_clampFun_diff_mul (c₀ := c₀) (c₁ := c₁)
    (q₁ := q₁) (q₂ := q₂) hU hU_bound
  have hinner : ∫ x in Ω, (clampFun c₀ c₁ (q₂ x) - clampFun c₀ c₁ (q₁ x)) *
        W1p.value u₂ x * W1p.value w x = inner ℝ (hm.toLp _) (W1p.value w) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_; filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  calc energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ clampFun c₀ c₁ (q₁ x)) w w
      = inner ℝ (hm.toLp _) (W1p.value w) := hsub_u.trans hinner
    _ ≤ |inner ℝ (hm.toLp _) (W1p.value w)| := le_abs_self _
    _ ≤ ‖hm.toLp _‖ * ‖W1p.value w‖ := abs_real_inner_le_norm _ _
    _ ≤ U * ‖q₁ - q₂‖ * ‖W1p.value w‖ := mul_le_mul_of_nonneg_right hm_norm (norm_nonneg _)

private lemma sq_cancel_le {C M x : ℝ} (hC : 0 < C) (hx : 0 ≤ x) (hM : 0 ≤ M)
    (hle : C * x ^ 2 ≤ M * x) : x ≤ M / C := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · exact div_nonneg hM hC.le
  · rw [le_div_iff₀ hC]
    exact le_of_mul_le_mul_right (by linarith [show x * C * x = C * x ^ 2 by ring]) hxpos

private lemma w1p0_norm_value_le (w : W1p0 volume Ω 2) :
    ‖W1p.value (w : W1p volume Ω 2)‖ ≤ ‖w‖ := by
  rw [← Submodule.norm_coe]; exact W1p.norm_value_le (w : W1p volume Ω 2)

/-- **Global $L^2(\Omega) \to H^1_0(\Omega)$ Lipschitz stability** for `ellipticWeakSolutionL2`
when $d = n + 1 \le 3$. -/
theorem exists_lipschitz_ellipticWeakSolutionL2 (hn : n + 1 < 4)
    (hΩ : IsBounded (domSet (n + 1) Ω)) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁)
    (f : Lp ℝ 2 (domMeas (n + 1) Ω)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ q₁ q₂ : Lp ℝ 2 (domMeas (n + 1) Ω),
      ‖ellipticWeakSolutionL2 hΩ hc₀ hc f q₁ - ellipticWeakSolutionL2 hΩ hc₀ hc f q₂‖ ≤
        L * ‖q₁ - q₂‖ := by
  obtain ⟨U, hU, hbound⟩ := exists_uniform_linfty_bound_ellipticWeakSolutionL2 hn hΩ f
  have hC : 0 < ellipticCoercivityConst hΩ := ellipticCoercivityConst_pos hΩ
  refine ⟨U / ellipticCoercivityConst hΩ, div_nonneg hU hC.le, fun q₁ q₂ ↦ ?_⟩
  let u₁ := ellipticWeakSolutionL2 hΩ hc₀ hc f q₁
  let u₂ := ellipticWeakSolutionL2 hΩ hc₀ hc f q₂
  let w : W1p0 volume Ω 2 := u₁ - u₂
  have hq₁_bound : ∀ᵐ x ∂domMeas (n + 1) Ω, clampFun c₀ c₁ (q₁ x) ∈ Icc 0 c₁ :=
    ae_of_all _ fun x ↦ ⟨hc₀.trans (clampFun_mem_Icc hc (q₁ x)).1,
      (clampFun_mem_Icc hc (q₁ x)).2⟩
  have hlow := ellipticCoercivityConst_mul_norm_sq_le hΩ
    (aestronglyMeasurable_clampFun_comp c₀ c₁ q₁) hq₁_bound w
  have hw₁ : energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ clampFun c₀ c₁ (q₁ x))
      (u₁ : W1p volume Ω 2) (w : W1p volume Ω 2) =
      ∫ x in Ω, f x * W1p.value (w : W1p volume Ω 2) x :=
    ((ellipticWeakSolutionL2_isWeakSolutionDirichlet_clamp hΩ hc₀ hc f
      q₁).energyFormH1_eq_dirichletForcing w).trans (dirichletForcing_apply_eq_setIntegral f _)
  have hw₂ : energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ clampFun c₀ c₁ (q₂ x))
      (u₂ : W1p volume Ω 2) (w : W1p volume Ω 2) =
      ∫ x in Ω, f x * W1p.value (w : W1p volume Ω 2) x :=
    ((ellipticWeakSolutionL2_isWeakSolutionDirichlet_clamp hΩ hc₀ hc f
      q₂).energyFormH1_eq_dirichletForcing w).trans (dirichletForcing_apply_eq_setIntegral f _)
  have hup := clamp_weakSol_energy_diff_le hc₀ hc hU
    (hw := (rfl : ((w : W1p volume Ω 2)) = (u₁ : W1p volume Ω 2) - (u₂ : W1p volume Ω 2)))
    hw₁ hw₂ (hbound hc₀ hc q₂)
  have hM : 0 ≤ U * ‖q₁ - q₂‖ := mul_nonneg hU (norm_nonneg _)
  have hcomb : ellipticCoercivityConst hΩ * ‖w‖ ^ 2 ≤ U * ‖q₁ - q₂‖ * ‖w‖ :=
    hlow.trans (hup.trans (mul_le_mul_of_nonneg_left (w1p0_norm_value_le w) hM))
  exact (sq_cancel_le hC (norm_nonneg w) hM hcomb).trans_eq (div_mul_eq_mul_div _ _ _).symm

theorem lipschitzWith_ellipticWeakSolutionL2 (hn : n + 1 < 4) (hΩ : IsBounded (domSet (n + 1) Ω))
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁) (f : Lp ℝ 2 (domMeas (n + 1) Ω)) :
    ∃ L : ℝ≥0, LipschitzWith L (ellipticWeakSolutionL2 hΩ hc₀ hc f) := by
  obtain ⟨L, hL, hlip⟩ := exists_lipschitz_ellipticWeakSolutionL2 hn hΩ hc₀ hc f
  exact ⟨L.toNNReal, LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ by
    simpa only [dist_eq_norm, Real.coe_toNNReal L hL] using hlip q₁ q₂⟩

@[fun_prop]
theorem continuous_ellipticWeakSolutionL2 (hn : n + 1 < 4) (hΩ : IsBounded (domSet (n + 1) Ω))
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁) (f : Lp ℝ 2 (domMeas (n + 1) Ω)) :
    Continuous (ellipticWeakSolutionL2 hΩ hc₀ hc f) :=
  (lipschitzWith_ellipticWeakSolutionL2 hn hΩ hc₀ hc f).choose_spec.continuous

end UniformBoundsAndStability

/-! ### 4. Pointwise Forward Map `G`, Noisy Observations (`\eqref{eqn1.2}`), and Non-Vacuity -/

section PointwiseForwardAndObservations

variable {n m : ℕ} {Ω : Opens (Euc (n + 1))}

/-- Pointwise observation forward map $G : L^2(\Omega) \to \mathbb{R}^m$ sending $q$ to
$(u(q)(x_1), \dots, u(q)(x_m))$ via `preciseRepresentative`. -/
def ellipticPointwiseForward (hΩ : IsBounded (domSet (n + 1) Ω)) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀)
    (hc : c₀ ≤ c₁) (f : Lp ℝ 2 (domMeas (n + 1) Ω)) (x : Fin m → Euc (n + 1))
    (q : Lp ℝ 2 (domMeas (n + 1) Ω)) : Euc m :=
  WithLp.toLp 2 fun i ↦ preciseRepresentative volume
    (W1p.value (ellipticWeakSolutionL2 hΩ hc₀ hc f q : W1p volume Ω 2)) (x i)

@[simp, grind =]
theorem ellipticPointwiseForward_apply (hΩ : IsBounded (domSet (n + 1) Ω)) {c₀ c₁ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁) (f : Lp ℝ 2 (domMeas (n + 1) Ω)) (x : Fin m → Euc (n + 1))
    (q : Lp ℝ 2 (domMeas (n + 1) Ω)) (i : Fin m) :
    ellipticPointwiseForward hΩ hc₀ hc f x q i = preciseRepresentative volume
      (W1p.value (ellipticWeakSolutionL2 hΩ hc₀ hc f q : W1p volume Ω 2)) (x i) := by
  unfold ellipticPointwiseForward; rfl

/-- Noisy observational data $u^\eta = G(q) + \eta$ (`\eqref{eqn1.2}`). -/
def ellipticNoisyObservation (hΩ : IsBounded (domSet (n + 1) Ω)) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀)
    (hc : c₀ ≤ c₁) (f : Lp ℝ 2 (domMeas (n + 1) Ω)) (x : Fin m → Euc (n + 1))
    (q : Lp ℝ 2 (domMeas (n + 1) Ω)) (η : Euc m) : Euc m :=
  ellipticPointwiseForward hΩ hc₀ hc f x q + η

theorem ellipticNoisyObservation_def (hΩ : IsBounded (domSet (n + 1) Ω)) {c₀ c₁ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁) (f : Lp ℝ 2 (domMeas (n + 1) Ω)) (x : Fin m → Euc (n + 1))
    (q : Lp ℝ 2 (domMeas (n + 1) Ω)) (η : Euc m) :
    ellipticNoisyObservation hΩ hc₀ hc f x q η =
      ellipticPointwiseForward hΩ hc₀ hc f x q + η := by
  unfold ellipticNoisyObservation; rfl

@[simp, grind =]
theorem ellipticNoisyObservation_apply (hΩ : IsBounded (domSet (n + 1) Ω)) {c₀ c₁ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁) (f : Lp ℝ 2 (domMeas (n + 1) Ω)) (x : Fin m → Euc (n + 1))
    (q : Lp ℝ 2 (domMeas (n + 1) Ω)) (η : Euc m) (i : Fin m) :
    ellipticNoisyObservation hΩ hc₀ hc f x q η i =
      ellipticPointwiseForward hΩ hc₀ hc f x q i + η i := by
  unfold ellipticNoisyObservation; rfl

/-- **Uniform boundedness of $G$** on $L^2(\Omega)$ for $x_i \in \Omega$ and $d \le 3$. -/
theorem exists_norm_ellipticPointwiseForward_le (hn : n + 1 < 4)
    (hΩ : IsBounded (domSet (n + 1) Ω)) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁)
    (f : Lp ℝ 2 (domMeas (n + 1) Ω)) {x : Fin m → Euc (n + 1)}
    (hx : ∀ i, x i ∈ domSet (n + 1) Ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q : Lp ℝ 2 (domMeas (n + 1) Ω),
      ‖ellipticPointwiseForward hΩ hc₀ hc f x q‖ ≤ M := by
  obtain ⟨U, hU, hbound⟩ := exists_uniform_linfty_bound_ellipticWeakSolutionL2 hn hΩ f
  refine ⟨Real.sqrt (m : ℝ) * U, mul_nonneg (Real.sqrt_nonneg _) hU, fun q ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Real.sqrt_nonneg _) hU, ?_⟩
  calc ∑ i : Fin m, ‖ellipticPointwiseForward hΩ hc₀ hc f x q i‖ ^ 2
      ≤ ∑ _ : Fin m, U ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [ellipticPointwiseForward_apply, Real.norm_eq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _)
          (abs_le_of_continuousOn_of_ae_abs_le
            (continuousOn_preciseRepresentative_ellipticWeakSolutionL2 hn hΩ hc₀ hc f q)
            (hx i) ?_) 2
        filter_upwards [hbound hc₀ hc q,
          W1p.ae_eq_preciseRepresentative
            (ellipticWeakSolutionL2 hΩ hc₀ hc f q : W1p volume Ω 2)] with y h1 h2
        rwa [← h2]
    _ = (m : ℝ) * U ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = (Real.sqrt (m : ℝ) * U) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]

private lemma memLp_diff_rhs_le {c₀ c₁ U Lh : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁) (hU : 0 ≤ U)
    {q₁ q₂ v₂ vw : Lp ℝ 2 (domMeas (n + 1) Ω)} (hU_bound : ∀ᵐ x ∂domMeas (n + 1) Ω, |v₂ x| ≤ U)
    (hwv : ‖vw‖ ≤ Lh * ‖q₁ - q₂‖) :
    ∃ h : Euc (n + 1) → ℝ,
      (∀ y, h y = (clampFun c₀ c₁ (q₂ y) - clampFun c₀ c₁ (q₁ y)) * v₂ y -
        clampFun c₀ c₁ (q₁ y) * vw y) ∧
      MemLp h (2 : ℝ≥0) (domMeas (n + 1) Ω) ∧
      (eLpNorm h (2 : ℝ≥0) (domMeas (n + 1) Ω)).toReal ≤ (U + c₁ * Lh) * ‖q₁ - q₂‖ := by
  let g₁ : Euc (n + 1) → ℝ := fun y ↦ (clampFun c₀ c₁ (q₂ y) - clampFun c₀ c₁ (q₁ y)) * v₂ y
  let g₂ : Euc (n + 1) → ℝ := fun y ↦ clampFun c₀ c₁ (q₁ y) * vw y
  obtain ⟨hm₁, hm₁_norm⟩ := memLp_clampFun_diff_mul (c₀ := c₀) (c₁ := c₁)
    (q₁ := q₁) (q₂ := q₂) hU hU_bound
  have hm₂ : MemLp g₂ 2 (domMeas (n + 1) Ω) :=
    MemLp.of_le_mul (Lp.memLp vw)
      ((aestronglyMeasurable_clampFun_comp c₀ c₁ q₁).mul (Lp.aestronglyMeasurable vw))
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_clampFun_le_of_nonneg hc₀ hc _) (abs_nonneg _))
  have hm₂_norm : ‖hm₂.toLp g₂‖ ≤ c₁ * (Lh * ‖q₁ - q₂‖) := by
    have hc₁ : 0 ≤ c₁ := hc₀.trans hc
    have hle : ‖hm₂.toLp g₂‖ ≤ c₁ * ‖vw‖ := by
      refine (Lp.norm_le_norm_of_ae_le (f := hm₂.toLp g₂) (g := c₁ • vw) ?_).trans_eq ?_
      · filter_upwards [hm₂.coeFn_toLp, Lp.coeFn_smul c₁ vw] with y hy hsm
        rw [hy, hsm, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc₁,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_clampFun_le_of_nonneg hc₀ hc _) (abs_nonneg _)
      · rw [norm_smul, Real.norm_of_nonneg hc₁]
    exact hle.trans (mul_le_mul_of_nonneg_left hwv hc₁)
  have hh_mem : MemLp (g₁ - g₂) (2 : ℝ≥0) (domMeas (n + 1) Ω) := by
    simpa only [ENNReal.coe_ofNat] using hm₁.sub hm₂
  refine ⟨g₁ - g₂, fun _ ↦ rfl, hh_mem, ?_⟩
  have hsub_lp : hh_mem.toLp (g₁ - g₂) = hm₁.toLp g₁ - hm₂.toLp g₂ := by
    refine Lp.ext ?_
    filter_upwards [hh_mem.coeFn_toLp, Lp.coeFn_sub (hm₁.toLp g₁) (hm₂.toLp g₂),
      hm₁.coeFn_toLp, hm₂.coeFn_toLp] with y h0 h1 h2 h3
    rw [h0, Pi.sub_apply, h1, Pi.sub_apply, h2, h3]
  rw [← Lp.norm_toLp _ hh_mem, hsub_lp]
  calc ‖hm₁.toLp g₁ - hm₂.toLp g₂‖ ≤ ‖hm₁.toLp g₁‖ + ‖hm₂.toLp g₂‖ := norm_sub_le _ _
    _ ≤ U * ‖q₁ - q₂‖ + c₁ * (Lh * ‖q₁ - q₂‖) := add_le_add hm₁_norm hm₂_norm
    _ = (U + c₁ * Lh) * ‖q₁ - q₂‖ := by ring

private lemma principal_energyFormH1_sub_eq {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁)
    {f q₁ q₂ : Lp ℝ 2 (domMeas (n + 1) Ω)} {u₁ u₂ v : W1p volume Ω 2} {h : Euc (n + 1) → ℝ}
    (hh_def : ∀ y, h y = (clampFun c₀ c₁ (q₂ y) - clampFun c₀ c₁ (q₁ y)) * W1p.value u₂ y -
      clampFun c₀ c₁ (q₁ y) * W1p.value (u₁ - u₂) y)
    (hw₁ : energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ clampFun c₀ c₁ (q₁ x)) u₁ v =
      ∫ x in Ω, f x * W1p.value v x)
    (hw₂ : energyFormH1 (fun _ ↦ 1) 0 (fun x ↦ clampFun c₀ c₁ (q₂ x)) u₂ v =
      ∫ x in Ω, f x * W1p.value v x) :
    energyFormH1 (fun _ ↦ 1) 0 0 (u₁ - u₂) v = ∫ y in Ω, h y * W1p.value v y := by
  have hc₁ := memLp_energyIntegrand_one_zero (aestronglyMeasurable_clampFun_comp c₀ c₁ q₁)
    fun y ↦ by simpa only [Real.norm_eq_abs] using abs_clampFun_le_of_nonneg hc₀ hc (q₁ y)
  have hc₂ := memLp_energyIntegrand_one_zero (aestronglyMeasurable_clampFun_comp c₀ c₁ q₂)
    fun y ↦ by simpa only [Real.norm_eq_abs] using abs_clampFun_le_of_nonneg hc₀ hc (q₂ y)
  have hc0 := memLp_energyIntegrand_one_zero (Ω := Ω) (c := 0) aestronglyMeasurable_const
    (gamma := 0) (fun _ ↦ by simp)
  have hs₁ := energyFormH1_one_zero_sub hc₁ hc0 u₁ v
  have hs₂ := energyFormH1_one_zero_sub hc₂ hc0 u₂ v
  have hws := energyFormH1_sub_left hc0 u₁ v u₂
  have hcl_int (q : Lp ℝ 2 (domMeas (n + 1) Ω)) (u : W1p volume Ω 2) :
      Integrable (fun y ↦ (clampFun c₀ c₁ (q y) - (0 : Euc (n + 1) → ℝ) y) *
        W1p.value u y * W1p.value v y) (domMeas (n + 1) Ω) := by
    have hqm : MemLp (fun y ↦ (clampFun c₀ c₁ (q y) - (0 : Euc (n + 1) → ℝ) y) *
        W1p.value u y) 2 (domMeas (n + 1) Ω) :=
      MemLp.of_le_mul (Lp.memLp (W1p.value u))
        (((aestronglyMeasurable_clampFun_comp c₀ c₁ q).sub aestronglyMeasurable_const).mul
          (Lp.aestronglyMeasurable (W1p.value u)))
        (ae_of_all _ fun y ↦ by
          rw [Pi.zero_apply, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_clampFun_le_of_nonneg hc₀ hc _) (abs_nonneg _))
    exact hqm.integrable_mul (Lp.memLp (W1p.value v))
  have hint : ∫ y in Ω, h y * W1p.value v y =
      (∫ y in Ω, (clampFun c₀ c₁ (q₂ y) - (0 : Euc (n + 1) → ℝ) y) *
        W1p.value u₂ y * W1p.value v y) -
      ∫ y in Ω, (clampFun c₀ c₁ (q₁ y) - (0 : Euc (n + 1) → ℝ) y) *
        W1p.value u₁ y * W1p.value v y := by
    rw [← integral_sub (hcl_int q₂ u₂) (hcl_int q₁ u₁)]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_sub_ae u₁ u₂] with y hy
    rw [hh_def y, hy, Pi.sub_apply, Pi.zero_apply]; ring
  linarith

private lemma coord_diff_le_of_ball {x₀ : Euc (n + 1)} {R D K Lh U c₁ nq : ℝ} (hR : 0 < R)
    (hD : 0 < D) (hball : Metric.ball x₀ R ⊆ domSet (n + 1) Ω) {u₁ u₂ : W1p volume Ω 2}
    (hc₁ : ContinuousOn (preciseRepresentative volume (W1p.value u₁)) Ω)
    (hc₂ : ContinuousOn (preciseRepresentative volume (W1p.value u₂)) Ω)
    {h : Euc (n + 1) → ℝ} (hh : MemLp h (2 : ℝ≥0) (domMeas (n + 1) Ω))
    (hwv : ‖W1p.value (u₁ - u₂)‖ ≤ Lh * nq)
    (hh_norm : (eLpNorm h (2 : ℝ≥0) (domMeas (n + 1) Ω)).toReal ≤ (U + c₁ * Lh) * nq)
    (hloc : ∀ᵐ y ∂volume.restrict (Metric.ball x₀ (R / 2)), |W1p.value (u₁ - u₂) y| ≤
      D * (R ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) *
        √(∫ z in Metric.ball x₀ R, W1p.value (u₁ - u₂) z ^ 2) +
        R ^ (2 - (Fintype.card (Fin (n + 1)) : ℝ) / ((2 : ℝ≥0) : ℝ)) *
          (eLpNorm h (2 : ℝ≥0) (volume.restrict (Metric.ball x₀ R))).toReal / 1))
    (hK : K = D * (R ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) * Lh +
      R ^ (2 - (Fintype.card (Fin (n + 1)) : ℝ) / ((2 : ℝ≥0) : ℝ)) * (U + c₁ * Lh))) :
    |preciseRepresentative volume (W1p.value u₁) x₀ -
      preciseRepresentative volume (W1p.value u₂) x₀| ≤ K * nq := by
  have hL2 : √(∫ z in Metric.ball x₀ R, W1p.value (u₁ - u₂) z ^ 2) ≤ Lh * nq := by
    have hmono : ∫ z in Metric.ball x₀ R, W1p.value (u₁ - u₂) z ^ 2 ≤
        ∫ z in Ω, W1p.value (u₁ - u₂) z ^ 2 :=
      integral_mono_measure (Measure.restrict_mono hball le_rfl)
        (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Lp.memLp (W1p.value (u₁ - u₂))).integrable_sq
    have hsq : √(∫ z in Ω, W1p.value (u₁ - u₂) z ^ 2) = ‖W1p.value (u₁ - u₂)‖ := by
      rw [W1p.integral_value_sq_eq_norm_value_sq, Real.sqrt_sq (norm_nonneg _)]
    exact (Real.sqrt_le_sqrt hmono).trans (hsq ▸ hwv)
  have hh_le : (eLpNorm h (2 : ℝ≥0) (volume.restrict (Metric.ball x₀ R))).toReal ≤
      (U + c₁ * Lh) * nq :=
    (ENNReal.toReal_mono (by simpa using hh.eLpNorm_ne_top)
      (eLpNorm_mono_measure h (Measure.restrict_mono hball le_rfl))).trans hh_norm
  let B₂ : Opens (Euc (n + 1)) := ⟨Metric.ball x₀ (R / 2), isOpen_ball⟩
  have hB₂Ω : domSet (n + 1) B₂ ⊆ domSet (n + 1) Ω :=
    (Metric.ball_subset_ball (half_le_self hR.le)).trans hball
  refine abs_le_of_continuousOn_of_ae_abs_le (Ω := B₂)
    (g := fun y ↦ preciseRepresentative volume (W1p.value u₁) y -
      preciseRepresentative volume (W1p.value u₂) y)
    ((hc₁.sub hc₂).mono hB₂Ω) (Metric.mem_ball_self (half_pos hR)) ?_
  filter_upwards [hloc, ae_restrict_of_ae_restrict_of_subset hB₂Ω (W1p.value_sub_ae u₁ u₂),
    ae_restrict_of_ae_restrict_of_subset hB₂Ω (W1p.ae_eq_preciseRepresentative u₁),
    ae_restrict_of_ae_restrict_of_subset hB₂Ω (W1p.ae_eq_preciseRepresentative u₂)]
    with y hy hwy h1y h2y
  rw [← h1y, ← h2y, ← Pi.sub_apply, ← hwy]
  refine hy.trans ?_
  rw [div_one, hK]
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg hR.le _))
    (mul_le_mul_of_nonneg_left hh_le (Real.rpow_nonneg hR.le _))) hD.le).trans_eq (by ring)

private lemma norm_toLp_sub_le_sqrt_sum {g₁ g₂ K : Fin m → ℝ} {nq : ℝ} (hnq : 0 ≤ nq)
    (hcoord : ∀ i, |g₁ i - g₂ i| ≤ K i * nq) :
    ‖WithLp.toLp 2 g₁ - WithLp.toLp 2 g₂‖ ≤ Real.sqrt (∑ i : Fin m, K i ^ 2) * nq := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Real.sqrt_nonneg _) hnq, ?_⟩
  calc ∑ i : Fin m, ‖(WithLp.toLp 2 g₁ - WithLp.toLp 2 g₂) i‖ ^ 2
      ≤ ∑ i : Fin m, (K i * nq) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [PiLp.sub_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    _ = (∑ i : Fin m, K i ^ 2) * nq ^ 2 := by simp_rw [mul_pow, ← Finset.sum_mul]
    _ = (Real.sqrt (∑ i : Fin m, K i ^ 2) * nq) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]

/-- **Global Lipschitz continuity of $G$** on $L^2(\Omega)$ for $x_i \in \Omega$ and $d \le 3$. -/
theorem exists_lipschitz_ellipticPointwiseForward (hn : n + 1 < 4)
    (hΩ : IsBounded (domSet (n + 1) Ω)) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁)
    (f : Lp ℝ 2 (domMeas (n + 1) Ω)) {x : Fin m → Euc (n + 1)}
    (hx : ∀ i, x i ∈ domSet (n + 1) Ω) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ q₁ q₂ : Lp ℝ 2 (domMeas (n + 1) Ω),
      ‖ellipticPointwiseForward hΩ hc₀ hc f x q₁ -
        ellipticPointwiseForward hΩ hc₀ hc f x q₂‖ ≤ L * ‖q₁ - q₂‖ := by
  have hrn : (Fintype.card (Fin (n + 1)) : ℝ) < 2 * ((2 : ℝ≥0) : ℝ) := by
    rw [Fintype.card_fin]; norm_num; exact_mod_cast hn
  obtain ⟨D, hD, hloc⟩ := exists_ae_abs_value_le_mul_add_of_memLp (mu := volume)
    (lam := 1) (Lam := 1) (by norm_num) hrn
  obtain ⟨U, hU, hU_bound⟩ := exists_uniform_linfty_bound_ellipticWeakSolutionL2 hn hΩ f
  obtain ⟨Lh, _, hLh_bound⟩ := exists_lipschitz_ellipticWeakSolutionL2 hn hΩ hc₀ hc f
  choose R hR_pos hR_ball using fun i ↦ Metric.isOpen_iff.1 Ω.isOpen (x i) (hx i)
  let K : Fin m → ℝ := fun i ↦ D * (R i ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) * Lh +
    R i ^ (2 - (Fintype.card (Fin (n + 1)) : ℝ) / ((2 : ℝ≥0) : ℝ)) * (U + c₁ * Lh))
  refine ⟨Real.sqrt (∑ i : Fin m, K i ^ 2), Real.sqrt_nonneg _, fun q₁ q₂ ↦ ?_⟩
  let u₁ := ellipticWeakSolutionL2 hΩ hc₀ hc f q₁
  let u₂ := ellipticWeakSolutionL2 hΩ hc₀ hc f q₂
  have hwv : ‖W1p.value ((u₁ : W1p volume Ω 2) - (u₂ : W1p volume Ω 2))‖ ≤ Lh * ‖q₁ - q₂‖ := by
    have hcoe : (u₁ : W1p volume Ω 2) - (u₂ : W1p volume Ω 2) =
        ((u₁ - u₂ : W1p0 volume Ω 2) : W1p volume Ω 2) := rfl
    rw [hcoe]
    exact (w1p0_norm_value_le (u₁ - u₂)).trans (hLh_bound q₁ q₂)
  obtain ⟨h, hh_def, hh_mem, hh_norm⟩ := memLp_diff_rhs_le hc₀ hc hU (hU_bound hc₀ hc q₂) hwv
  have hdiff_eq : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 0 ((u₁ : W1p volume Ω 2) - (u₂ : W1p volume Ω 2))
        (v : W1p volume Ω 2) = ∫ y in Ω, h y * W1p.value (v : W1p volume Ω 2) y := fun v ↦
    principal_energyFormH1_sub_eq hc₀ hc hh_def
      (ellipticWeakSolutionL2_isWeakSolutionDirichlet_clamp hΩ hc₀ hc f q₁
        |>.energyFormH1_eq_dirichletForcing v |>.trans (dirichletForcing_apply_eq_setIntegral f _))
      (ellipticWeakSolutionL2_isWeakSolutionDirichlet_clamp hΩ hc₀ hc f q₂
        |>.energyFormH1_eq_dirichletForcing v |>.trans (dirichletForcing_apply_eq_setIntegral f _))
  unfold ellipticPointwiseForward
  exact norm_toLp_sub_le_sqrt_sum (norm_nonneg _) fun i ↦
    coord_diff_le_of_ball (hR_pos i) hD (hR_ball i)
      (continuousOn_preciseRepresentative_ellipticWeakSolutionL2 hn hΩ hc₀ hc f q₁)
      (continuousOn_preciseRepresentative_ellipticWeakSolutionL2 hn hΩ hc₀ hc f q₂) hh_mem hwv
      hh_norm (hloc (Omega := Ω) (a := fun _ ↦ 1) (f := h)
        (u := (u₁ : W1p volume Ω 2) - (u₂ : W1p volume Ω 2)) (x₀ := x i) (R := R i)
        (uniformlyEllipticOn_const_one_one (domSet (n + 1) Ω)) aestronglyMeasurable_const
        (hh_mem.mono_measure (Measure.restrict_mono (hR_ball i) le_rfl))
        hdiff_eq (hR_pos i) (hR_ball i)) rfl

theorem lipschitzWith_ellipticPointwiseForward (hn : n + 1 < 4)
    (hΩ : IsBounded (domSet (n + 1) Ω)) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁)
    (f : Lp ℝ 2 (domMeas (n + 1) Ω)) {x : Fin m → Euc (n + 1)}
    (hx : ∀ i, x i ∈ domSet (n + 1) Ω) :
    ∃ L : ℝ≥0, LipschitzWith L (ellipticPointwiseForward hΩ hc₀ hc f x) := by
  obtain ⟨L, hL, hlip⟩ := exists_lipschitz_ellipticPointwiseForward hn hΩ hc₀ hc f hx
  exact ⟨L.toNNReal, LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ by
    simpa only [dist_eq_norm, Real.coe_toNNReal L hL] using hlip q₁ q₂⟩

@[fun_prop]
theorem continuous_ellipticPointwiseForward (hn : n + 1 < 4)
    (hΩ : IsBounded (domSet (n + 1) Ω)) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁)
    (f : Lp ℝ 2 (domMeas (n + 1) Ω)) {x : Fin m → Euc (n + 1)}
    (hx : ∀ i, x i ∈ domSet (n + 1) Ω) :
    Continuous (ellipticPointwiseForward hΩ hc₀ hc f x) :=
  (lipschitzWith_ellipticPointwiseForward hn hΩ hc₀ hc f hx).choose_spec.continuous

end PointwiseForwardAndObservations

/-- Borel measurability of `ellipticPointwiseForward` composed with any continuous map `ι` into
$L^2(\Omega)$ (in particular `id` when $L^2(\Omega)$ carries its Borel $\sigma$-algebra). -/
@[fun_prop]
theorem measurable_ellipticPointwiseForward {n m : ℕ} {Ω : Opens (Euc (n + 1))} {Z : Type*}
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] (hn : n + 1 < 4)
    (hΩ : IsBounded (domSet (n + 1) Ω)) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁)
    (f : Lp ℝ 2 (domMeas (n + 1) Ω)) {x : Fin m → Euc (n + 1)}
    (hx : ∀ i, x i ∈ domSet (n + 1) Ω) {ι : Z → Lp ℝ 2 (domMeas (n + 1) Ω)} (hι : Continuous ι) :
    Measurable fun z ↦ ellipticPointwiseForward hΩ hc₀ hc f x (ι z) :=
  ((continuous_ellipticPointwiseForward hn hΩ hc₀ hc f hx).comp hι).measurable

/-- **Non-vacuity witness on $(0, 1)$**: joint satisfiability of `admissiblePotentialSet`,
`admissiblePotentialL2Set`, non-trivial weak solution `ellipticWeakSolutionL2 ≠ 0`, continuity
of `ellipticPointwiseForward`, and `ellipticNoisyObservation` (`\eqref{eqn1.1}`, `\eqref{eqnK}`,
`\eqref{eqn1.2}`). -/
theorem unitInterval_ellipticForward_nonvacuity :
    let Ω := intervalDomain (0 : ℝ) 1
    let hΩ : IsBounded (domSet 1 Ω) := isBounded_intervalDomain
    let _ : IsFiniteMeasure (domMeas 1 Ω) := isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
    let f : Lp ℝ 2 (domMeas 1 Ω) := Lp.const 2 (domMeas 1 Ω) 1
    let q₀ : Lp ℝ ∞ (domMeas 1 Ω) := Lp.const ∞ (domMeas 1 Ω) 1
    let x : Fin 1 → Euc 1 := fun _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 2 : ℝ)
    let η : Euc 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 10 : ℝ)
    let u := ellipticWeakSolutionL2 hΩ (c₀ := 1 / 2) (c₁ := 2) (by norm_num) (by norm_num) f
      (admissiblePotentialToL2 hΩ q₀)
    q₀ ∈ admissiblePotentialSet Ω (1 / 2) 2 ∧
      admissiblePotentialToL2 hΩ q₀ ∈ admissiblePotentialL2Set Ω (1 / 2) 2 ∧
      IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (⇑q₀) f u ∧ u ≠ 0 ∧
      Continuous (ellipticPointwiseForward hΩ (c₀ := 1 / 2) (c₁ := 2)
        (by norm_num) (by norm_num) f x) ∧
      ellipticNoisyObservation hΩ (c₀ := 1 / 2) (c₁ := 2) (by norm_num) (by norm_num) f x
        (admissiblePotentialToL2 hΩ q₀) η =
        ellipticPointwiseForward hΩ (c₀ := 1 / 2) (c₁ := 2) (by norm_num) (by norm_num) f x
          (admissiblePotentialToL2 hΩ q₀) + η := by
  dsimp only
  let Ω := intervalDomain (0 : ℝ) 1
  have hΩ : IsBounded (domSet 1 Ω) := isBounded_intervalDomain
  let _ : IsFiniteMeasure (domMeas 1 Ω) := isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  let f : Lp ℝ 2 (domMeas 1 Ω) := Lp.const 2 (domMeas 1 Ω) 1
  let q₀ : Lp ℝ ∞ (domMeas 1 Ω) := Lp.const ∞ (domMeas 1 Ω) 1
  let x : Fin 1 → Euc 1 := fun _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 2 : ℝ)
  let η : Euc 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 10 : ℝ)
  let u := ellipticWeakSolutionL2 hΩ (c₀ := 1 / 2) (c₁ := 2) (by norm_num) (by norm_num) f
    (admissiblePotentialToL2 hΩ q₀)
  have hq₀_mem : q₀ ∈ admissiblePotentialSet Ω (1 / 2) 2 := by
    rw [mem_admissiblePotentialSet_iff]
    filter_upwards [Lp.coeFn_const ∞ (domMeas 1 Ω) (1 : ℝ)] with y hy
    rw [hy, Function.const_apply]; constructor <;> norm_num
  have hx_mem : ∀ i : Fin 1, x i ∈ domSet 1 Ω := fun _ ↦
    mem_intervalDomain.2 (by simp [x]; norm_num)
  have hu_sol : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (⇑q₀) f u :=
    ellipticWeakSolutionL2_eq_of_mem_admissiblePotentialSet hΩ (c₀ := 1 / 2) (c₁ := 2)
      (by norm_num) (by norm_num) f hq₀_mem
  have hu_ne : u ≠ 0 := by
    intro hu0
    obtain ⟨g, hgs, hgc, hg, hgr, hgx⟩ :=
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Ω.isOpen.mem_nhds (hx_mem 0))
    let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
    have htest := hu_sol.energyFormH1_eq_dirichletForcing
      ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    rw [hu0] at htest
    have hzero : energyFormH1 (fun _ ↦ 1) 0 (⇑q₀)
        ((0 : W1p0 volume Ω 2) : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 φ) = 0 := by
      simpa only [Submodule.coe_zero] using energyFormH1_zero_left (mu := volume) (Omega := Ω)
        (fun _ ↦ 1) 0 (⇑q₀) (W1p.ofTestFunctionₗ volume Ω 2 φ)
    rw [hzero, dirichletForcing_apply_eq_setIntegral] at htest
    have hf_ae : ∫ y in Ω, f y * W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) y =
        ∫ y in Ω, g y := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 (domMeas 1 Ω) (1 : ℝ),
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ] with y hyf hyg
      rw [hyf, hyg, Function.const_apply, one_mul]; rfl
    have hg_pos : 0 < ∫ y in Ω, g y := by
      have hg_nn : 0 ≤ᵐ[domMeas 1 Ω] g := ae_of_all _ fun y ↦ (hgr (mem_range_self y)).1
      have hg_int : IntegrableOn g Ω :=
        (hg.continuous.integrable_of_hasCompactSupport hgc).integrableOn
      rw [setIntegral_pos_iff_support_of_nonneg_ae hg_nn hg_int]
      refine lt_of_lt_of_le (((isOpen_Ioi.preimage hg.continuous).inter Ω.isOpen).measure_pos
        volume ⟨x 0, by simp [hgx], hx_mem 0⟩)
        (measure_mono fun y hy ↦ ⟨ne_of_gt hy.1, hy.2⟩)
    linarith [htest, hf_ae]
  exact ⟨hq₀_mem, admissiblePotentialToL2_mem_admissiblePotentialL2Set hΩ hq₀_mem, hu_sol,
    hu_ne, continuous_ellipticPointwiseForward (by norm_num) hΩ (by norm_num) (by norm_num) f
      hx_mem, ellipticNoisyObservation_def _ _ _ _ _ _ _⟩

end Papers.arxiv_2504_01360
