module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Usevitch, Jackson Sahleen, "Safety
   for Time-Varying Parameterized Sets Using Control Barrier Function Methods",
   arXiv:2503.12003, https://arxiv.org/abs/2503.12003v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12003.ConvexOptimalPoints
public import Papers.arxiv_2503_12003.DistanceKKTDefs
public import Papers.arxiv_2503_12003.HessianComposition
public import Papers.arxiv_2503_12003.LogSumExpSet

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Section III-B (Part 1): KKT Implicit Localization and Saddle-Point Inversion

This module formalizes the first half of Section III-B (`\label{sec:differentiability}`,
`root.tex:297-412`, `636-650`) of James Usevitch and Jackson Sahleen, *"Safety for Time-Varying
Parameterized Sets Using Control Barrier Function Methods"* (`arXiv:2503.12003v1`):

1. **KKT equivalence with $\mathcal{G}(\bm z^*, \bm \mu^*, \bm \theta) = 0$ (`root.tex:311-320`)**:
   `isParametricKKT_iff_kktImplicitMap_eq_zero`,
   `strictComplementarity_partition_of_kktImplicitMap_eq_zero`.
2. **Theorem 1 (`\label{thm:differentiable}`, `\cite{barratt2018differentiability}`,
   `root.tex:335-342`)**: `exists_implicit_kkt_localization`, `barratt_jacobian_matrix_eq`, and
   the full convex-optimization KKT localization `exists_convex_kkt_solution_localization` proving
   that the localized $(\bm z(\bm \theta), \bm \mu(\bm \theta))$ remains primal-feasible,
   dual-nonnegative, KKT-stationary, and globally optimal (`IsMinOn`) on a neighborhood $Q$.
3. **Lemma 7 (`\label{lem:strict_complementarity_holds}`, `root.tex:349-352`, `636-649`)**:
   `distDiffHessianBlock_mulVec_sumElim`, `distDiffHessianBlock_mulVec_eq_neg_smul_iff`,
   `mu_pos_and_grad_ne_zero_of_kkt_disjoint`, `holdsStrictComplementarity_of_disjoint_overapprox`,
   and the end-to-end `exists_kkt_strictComplementarity_of_standardConditions` deriving strict
   complementarity directly from Definition 2, Assumption 3, and disjoint overapproximations via
   Slater's condition.
4. **Block saddle-point matrix inversion (`root.tex:365-412`)**:
   `posSemidef_distDiffHessianBlock`, `posDef_fromBlocks_smul`, `posDef_lseDistKKTBlockA`,
   `isUnit_lseDistKKTBlockA`, `mulVec_injective_transpose_lseDistKKTBlockB`,
   `hasFullRowRank_lseDistKKTBlockB`, `posDef_mul_inv_mul_transpose`, `posDef_diagonal_mu`,
   `isUnit_diagonal_mu_mul_schur`, `blockSaddlePointInv`, `blockSaddlePoint_mul_invFormula`,
   `isUnit_kktJacobianNu_of_active`, and `isUnit_kktJacobianNu_lseDist`.
-/

public section

namespace Papers.arxiv_2503_12003

open ContDiff Filter Matrix Metric Set Topology
open scoped RealInnerProductSpace

/-! ## 1. Equivalence of KKT Conditions with $\mathcal{G}(\bm z^*, \bm \mu^*, \bm \theta) = 0$ -/

/-- Under primal feasibility $\mathcal{F}_i(\bm z^*, \bm \theta) \le 0$ and dual nonnegativity
$\mu_i^* \ge 0$, the KKT conditions hold if and only if the implicit residual map
$\mathcal{G}(\bm z^*, \bm \mu^*, \bm \theta) = 0$ (`\label{eq:G^implicit}`, `root.tex:315-320`). -/
theorem isParametricKKT_iff_kktImplicitMap_eq_zero {n m p : ℕ}
    (gradF0 : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (F : Fin m → (Fin n → ℝ) → (Fin p → ℝ) → ℝ)
    (gradF : Fin m → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (zStar : Fin n → ℝ) (muStar : Fin m → ℝ) (theta : Fin p → ℝ)
    (hPrimal : ∀ i : Fin m, F i zStar theta ≤ 0) (hDual : ∀ i : Fin m, 0 ≤ muStar i) :
    IsParametricKKT gradF0 F gradF zStar muStar theta ↔
      kktImplicitMap gradF0 F gradF zStar muStar theta = 0 := by
  constructor
  · intro h
    ext (j | i)
    · simpa only [kktImplicitMap_inl, Pi.zero_apply] using h.stationarity j
    · simpa only [kktImplicitMap_inr, Pi.zero_apply] using h.compl_slackness i
  · intro h
    refine ⟨hPrimal, hDual, fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa only [kktImplicitMap_inr, Pi.zero_apply] using congr_fun h (Sum.inr i)
    · simpa only [kktImplicitMap_inl, Pi.zero_apply] using congr_fun h (Sum.inl j)

/-- Under strict complementarity and $\mathcal{G}(\bm z^*, \bm \mu^*, \bm \theta) = 0$, each
constraint index $i$ satisfies either $\mu_i^* = 0 \wedge \mathcal{F}_i(\bm z^*, \bm \theta) \neq 0$
(strictly inactive) or $\mu_i^* \neq 0 \wedge \mathcal{F}_i(\bm z^*, \bm \theta) = 0$ (strictly
active) (`root.tex:315-320`). -/
theorem strictComplementarity_partition_of_kktImplicitMap_eq_zero {n m p : ℕ}
    (gradF0 : (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (F : Fin m → (Fin n → ℝ) → (Fin p → ℝ) → ℝ)
    (gradF : Fin m → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (zStar : Fin n → ℝ) (muStar : Fin m → ℝ) (theta : Fin p → ℝ)
    (hSC : HoldsStrictComplementarity muStar (fun i ↦ F i zStar theta))
    (hG : kktImplicitMap gradF0 F gradF zStar muStar theta = 0) (i : Fin m) :
    (muStar i = 0 ∧ F i zStar theta ≠ 0) ∨ (muStar i ≠ 0 ∧ F i zStar theta = 0) := by
  have hcompl : muStar i * F i zStar theta = 0 := by
    simpa only [kktImplicitMap_inr, Pi.zero_apply] using congr_fun hG (Sum.inr i)
  have hnot : ¬ (muStar i = 0 ∧ F i zStar theta = 0) := holdsStrictComplementarity_iff.mp hSC i
  rcases mul_eq_zero.mp hcompl with hmu | hF
  · exact Or.inl ⟨hmu, fun hF ↦ hnot ⟨hmu, hF⟩⟩
  · exact Or.inr ⟨fun hmu ↦ hnot ⟨hmu, hF⟩, hF⟩

/-! ## 2. Theorem 1: Implicit Function Theorem for Convex KKT Systems (`root.tex:335-342`) -/

private lemma isOpen_isInvertible_clm (ENu : Type*)
    [NormedAddCommGroup ENu] [NormedSpace ℝ ENu] [CompleteSpace ENu] :
    IsOpen {T : ENu →L[ℝ] ENu | T.IsInvertible} := by
  have hEq : {T : ENu →L[ℝ] ENu | T.IsInvertible} = {T : ENu →L[ℝ] ENu | IsUnit T} := by
    ext T
    constructor
    · intro hT
      exact ⟨⟨T, T.inverse, hT.self_comp_inverse, hT.inverse_comp_self⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ContinuousLinearMap.IsInvertible.of_inverse u.mul_inv u.inv_mul
  rw [hEq]
  exact Units.isOpen

/-- Abstract implicit localization step of **Theorem 1** (`\label{thm:differentiable}`,
`\cite{barratt2018differentiability}`, `root.tex:335-342`): given a $C^k$ ($k \ge 1$) map
$G : E_\theta \times E_\nu \to E_\nu$ with $G(\theta_0, \nu^*) = 0$ and invertible partial Fréchet
derivative $D_\nu G(\theta_0, \nu^*)$, there exist open neighborhoods $Q \ni \theta_0$ and
$V \ni \nu^*$ and a $C^1$ (and $C^k$ at $\theta_0$) single-valued localization
$\nu : E_\theta \to E_\nu$ satisfying $\nu(\theta_0) = \nu^*$, $\nu(Q) \subseteq V$, local
uniqueness $G(\theta, \nu') = 0 \iff \nu' = \nu(\theta)$ on $Q \times V$, invertibility of
$D_\nu G(\theta, \nu(\theta))$ on $Q$, and Barratt's Jacobian identity at every $\theta \in Q$. -/
theorem exists_implicit_kkt_localization {ETheta ENu : Type*}
    [NormedAddCommGroup ETheta] [NormedSpace ℝ ETheta] [CompleteSpace ETheta]
    [NormedAddCommGroup ENu] [NormedSpace ℝ ENu] [CompleteSpace ENu]
    {G : ETheta × ENu → ENu} {theta0 : ETheta} {nuStar : ENu} {k : ℕ∞ω}
    (hG : ContDiffAt ℝ k G (theta0, nuStar)) (hk : k ≠ 0) (hZero : G (theta0, nuStar) = 0)
    (hInv : (fderiv ℝ G (theta0, nuStar) ∘L ContinuousLinearMap.inr ℝ ETheta ENu).IsInvertible) :
    ∃ (Q : Set ETheta) (V : Set ENu) (nu : ETheta → ENu),
      IsOpen Q ∧ IsOpen V ∧ theta0 ∈ Q ∧ nuStar ∈ V ∧ nu theta0 = nuStar ∧
      (∀ theta ∈ Q, nu theta ∈ V) ∧
      (∀ theta ∈ Q, ∀ nu' ∈ V, G (theta, nu') = 0 ↔ nu' = nu theta) ∧
      (∀ theta ∈ Q, G (theta, nu theta) = 0) ∧
      ContDiffOn ℝ (1 : ℕ∞ω) nu Q ∧ ContDiffAt ℝ k nu theta0 ∧
      (∀ theta ∈ Q,
        (fderiv ℝ G (theta, nu theta) ∘L ContinuousLinearMap.inr ℝ ETheta ENu).IsInvertible) ∧
      (∀ theta ∈ Q, HasStrictFDerivAt nu
        (-(fderiv ℝ G (theta, nu theta) ∘L ContinuousLinearMap.inr ℝ ETheta ENu).inverse ∘L
          (fderiv ℝ G (theta, nu theta) ∘L ContinuousLinearMap.inl ℝ ETheta ENu)) theta) := by
  have h1le : (1 : ℕ∞ω) ≤ k := by
    cases k with
    | top => exact le_top
    | coe m =>
      cases m with
      | top => exact WithTop.coe_le_coe.mpr le_top
      | coe n =>
        have hn : n ≠ 0 := by intro h0; subst h0; exact hk rfl
        exact WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.one_le_iff_ne_zero.mpr hn))
  let nu : ETheta → ENu := hG.implicitFunction hk hInv
  have hnu0 : nu theta0 = nuStar := hG.implicitFunction_apply_self hk hInv
  have hnu_cd : ContDiffAt ℝ k nu theta0 := hG.contDiffAt_implicitFunction hk hInv
  have hnu_cd1 : ContDiffAt ℝ (1 : ℕ∞ω) nu theta0 := hnu_cd.of_le h1le
  have hG1 : ContDiffAt ℝ (1 : ℕ∞ω) G (theta0, nuStar) := hG.of_le h1le
  have hEv_cdG : ∀ᶠ p in 𝓝 (theta0, nuStar), ContDiffAt ℝ (1 : ℕ∞ω) G p :=
    hG1.eventually (by decide)
  have hEv_iff : ∀ᶠ p in 𝓝 (theta0, nuStar), G p = 0 ↔ nu p.1 = p.2 := by
    simpa only [nu, hZero] using hG.eventually_apply_eq_iff_implicitFunction hk hInv
  have hEv_inv : ∀ᶠ p in 𝓝 (theta0, nuStar),
      (fderiv ℝ G p ∘L ContinuousLinearMap.inr ℝ ETheta ENu).IsInvertible := by
    let pull : (ETheta × ENu →L[ℝ] ENu) →L[ℝ] (ENu →L[ℝ] ENu) :=
      (ContinuousLinearMap.compL ℝ ENu (ETheta × ENu) ENu).flip
        (ContinuousLinearMap.inr ℝ ETheta ENu)
    have hcont : ContinuousAt (fun p ↦ pull (fderiv ℝ G p)) (theta0, nuStar) :=
      pull.continuous.continuousAt.comp ((hG1.fderiv_right (m := 0) (by decide)).continuousAt)
    exact hcont.eventually ((isOpen_isInvertible_clm ENu).mem_nhds hInv)
  have hProdEv : ∀ᶠ p : ETheta × ENu in 𝓝 theta0 ×ˢ 𝓝 nuStar,
      ContDiffAt ℝ (1 : ℕ∞ω) G p ∧ (G p = 0 ↔ nu p.1 = p.2) ∧
        (fderiv ℝ G p ∘L ContinuousLinearMap.inr ℝ ETheta ENu).IsInvertible := by
    rw [← nhds_prod_eq]
    filter_upwards [hEv_cdG, hEv_iff, hEv_inv] with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rcases Filter.eventually_prod_iff.mp hProdEv with ⟨P1, hP1, P2, hP2, hP12⟩
  rcases _root_.eventually_nhds_iff.mp hP1 with ⟨Q1, hQ1_sub, hQ1_open, htheta0_Q1⟩
  rcases _root_.eventually_nhds_iff.mp hP2 with ⟨V, hV_sub, hV_open, hnuStar_V⟩
  have hEv_Q : ∀ᶠ theta in 𝓝 theta0,
      theta ∈ Q1 ∧ nu theta ∈ V ∧ G (theta, nu theta) = 0 ∧ ContDiffAt ℝ (1 : ℕ∞ω) nu theta := by
    have h1 : ∀ᶠ theta in 𝓝 theta0, theta ∈ Q1 := hQ1_open.mem_nhds htheta0_Q1
    have h2 : ∀ᶠ theta in 𝓝 theta0, nu theta ∈ V :=
      hnu_cd1.continuousAt.eventually (hV_open.mem_nhds (by simpa [hnu0] using hnuStar_V))
    have h3 : ∀ᶠ theta in 𝓝 theta0, G (theta, nu theta) = 0 := by
      simpa only [nu, hZero] using hG.eventually_apply_implicitFunction hk hInv
    have h4 : ∀ᶠ theta in 𝓝 theta0, ContDiffAt ℝ (1 : ℕ∞ω) nu theta :=
      hnu_cd1.eventually (by decide)
    filter_upwards [h1, h2, h3, h4] with theta a b c d
    exact ⟨a, b, c, d⟩
  rcases _root_.eventually_nhds_iff.mp hEv_Q with ⟨Q, hQ_prop, hQ_open, htheta0_Q⟩
  refine ⟨Q, V, nu, hQ_open, hV_open, htheta0_Q, hnuStar_V, hnu0,
    fun theta ht ↦ (hQ_prop theta ht).2.1,
    fun theta ht nu' hnu' ↦ ?_,
    fun theta ht ↦ (hQ_prop theta ht).2.2.1,
    fun theta ht ↦ (hQ_prop theta ht).2.2.2.contDiffWithinAt,
    hnu_cd,
    fun theta ht ↦ (hP12 (hQ1_sub theta (hQ_prop theta ht).1)
      (hV_sub (nu theta) (hQ_prop theta ht).2.1)).2.2,
    fun theta ht ↦ ?_⟩
  · have hiff := (hP12 (hQ1_sub theta (hQ_prop theta ht).1) (hV_sub nu' hnu')).2.1
    simpa [eq_comm] using hiff
  · have hP := hP12 (hQ1_sub theta (hQ_prop theta ht).1)
      (hV_sub (nu theta) (hQ_prop theta ht).2.1)
    have hGt : ContDiffAt ℝ (1 : ℕ∞ω) G (theta, nu theta) := hP.1
    have hInvt := hP.2.2
    have hZero_t : G (theta, nu theta) = 0 := (hQ_prop theta ht).2.2.1
    have hEq_loc : nu =ᶠ[𝓝 theta] hGt.implicitFunction (by decide) hInvt := by
      have hEv_t := hGt.eventually_apply_eq_iff_implicitFunction (by decide) hInvt
      have hpair_cont : ContinuousAt (fun x ↦ (x, nu x)) theta :=
        continuousAt_id.prodMk (hQ_prop theta ht).2.2.2.continuousAt
      have hpull := hpair_cont.eventually hEv_t
      have hQ_nhds : ∀ᶠ x in 𝓝 theta, x ∈ Q := hQ_open.mem_nhds ht
      filter_upwards [hpull, hQ_nhds] with x hx hxQ
      exact (hx.mp ((hQ_prop x hxQ).2.2.1.trans hZero_t.symm)).symm
    exact (hGt.hasStrictFDerivAt_implicitFunction (by decide) hInvt).congr_of_eventuallyEq
      hEq_loc.symm

/-- Parametric KKT residual map $G(\bm \theta, (\bm z, \bm \mu)) = (\nabla_{\bm z} \mathcal{F}_0 +
\sum_i \mu_i \nabla_{\bm z} \mathcal{F}_i, (\mu_i \mathcal{F}_i)_i)$ for convex programs on
$\mathbb{R}^n$ with $m$ inequality constraints (`\label{eq:G^implicit}`, `root.tex:315-320`). -/
noncomputable def convexKKTResidualMap {n m : ℕ} {ETheta : Type*}
    (F0 : EuclideanSpace ℝ (Fin n) → ETheta → ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin n) → ETheta → ℝ)
    (p : ETheta × (EuclideanSpace ℝ (Fin n) × (Fin m → ℝ))) :
    EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) :=
  (gradient (fun w ↦ F0 w p.1) p.2.1 +
      ∑ i : Fin m, p.2.2 i • gradient (fun w ↦ F i w p.1) p.2.1,
    fun i : Fin m ↦ p.2.2 i * F i p.2.1 p.1)

theorem convexKKTResidualMap_def {n m : ℕ} {ETheta : Type*}
    (F0 : EuclideanSpace ℝ (Fin n) → ETheta → ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin n) → ETheta → ℝ)
    (p : ETheta × (EuclideanSpace ℝ (Fin n) × (Fin m → ℝ))) :
    convexKKTResidualMap F0 F p =
      (gradient (fun w ↦ F0 w p.1) p.2.1 +
          ∑ i : Fin m, p.2.2 i • gradient (fun w ↦ F i w p.1) p.2.1,
        fun i : Fin m ↦ p.2.2 i * F i p.2.1 p.1) := by rfl

/-- **Theorem 1 (Full Convex KKT Solution Localization)** (`\label{thm:differentiable}`,
`\cite{barratt2018differentiability}`, `root.tex:303-342`): for a parametric convex problem
$\min_{\bm z} \mathcal{F}_0(\bm z, \bm \theta)$ subject to $\mathcal{F}_i(\bm z, \bm \theta) \le 0$
with KKT residual map $G = \mathrm{convexKKTResidualMap}(\mathcal{F}_0, \mathcal{F})$ that is $C^1$
at $(\bm \theta_0, (\bm z^*, \bm \mu^*))$, if $(\bm z^*, \bm \mu^*)$ is a strictly complementary
KKT solution at $\bm \theta_0$ and $D_\nu G(\bm \theta_0, (\bm z^*, \bm \mu^*))$ is invertible,
then there exist open neighborhoods $Q \ni \bm \theta_0$ and $V \ni (\bm z^*, \bm \mu^*)$ and a
$C^1$ single-valued localization $\bm \theta \mapsto \bm \nu(\bm \theta) = (\bm z(\bm \theta),
\bm \mu(\bm \theta))$ such that:
1. $\bm \nu(\bm \theta_0) = (\bm z^*, \bm \mu^*)$ and $\bm \nu(Q) \subseteq V$,
2. local uniqueness: for every $\bm \theta \in Q$ and $\bm \nu' \in V$,
   $G(\bm \theta, \bm \nu') = 0 \iff \bm \nu' = \bm \nu(\bm \theta)$,
3. for every $\bm \theta \in Q$, $\bm z(\bm \theta)$ is feasible ($\mathcal{F}_i(\bm z(\bm \theta),
   \bm \theta) \le 0$), $\bm \mu(\bm \theta) \ge 0$, $G(\bm \theta, \bm \nu(\bm \theta)) = 0$, and
   $\bm z(\bm \theta)$ globally minimizes $\mathcal{F}_0(\cdot, \bm \theta)$ over
   $\{\bm z \mid \forall i, \mathcal{F}_i(\bm z, \bm \theta) \le 0\}$, and
4. $\bm \nu$ is $C^1$ on $Q$ (`ContDiffOn ℝ 1 nu Q`) and for every $\bm \theta \in Q$ its strict
   Fréchet derivative is given by Barratt's formula. -/
theorem exists_convex_kkt_solution_localization {n m : ℕ} {ETheta : Type*}
    [NormedAddCommGroup ETheta] [NormedSpace ℝ ETheta] [CompleteSpace ETheta]
    {F0 : EuclideanSpace ℝ (Fin n) → ETheta → ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin n) → ETheta → ℝ}
    {theta0 : ETheta} {zStar : EuclideanSpace ℝ (Fin n)} {muStar : Fin m → ℝ}
    (hF0_conv : ∀ theta, ConvexOn ℝ Set.univ (fun z ↦ F0 z theta))
    (hF_conv : ∀ i theta, ConvexOn ℝ Set.univ (fun z ↦ F i z theta))
    (hF0_diff : ∀ z theta, DifferentiableAt ℝ (fun w ↦ F0 w theta) z)
    (hF_diff : ∀ i z theta, DifferentiableAt ℝ (fun w ↦ F i w theta) z)
    (hF_cont : ∀ i, ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ETheta ↦ F i p.1 p.2)
      (zStar, theta0))
    (hPrimal : ∀ i : Fin m, F i zStar theta0 ≤ 0)
    (hDual : ∀ i : Fin m, 0 ≤ muStar i)
    (hSC : HoldsStrictComplementarity muStar (fun i ↦ F i zStar theta0))
    (hG_cd : ContDiffAt ℝ (1 : ℕ∞ω) (convexKKTResidualMap F0 F) (theta0, (zStar, muStar)))
    (hZero : convexKKTResidualMap F0 F (theta0, (zStar, muStar)) = 0)
    (hInv : (fderiv ℝ (convexKKTResidualMap F0 F) (theta0, (zStar, muStar)) ∘L
      ContinuousLinearMap.inr ℝ ETheta (EuclideanSpace ℝ (Fin n) × (Fin m → ℝ))).IsInvertible) :
    ∃ (Q : Set ETheta) (V : Set (EuclideanSpace ℝ (Fin n) × (Fin m → ℝ)))
      (nu : ETheta → EuclideanSpace ℝ (Fin n) × (Fin m → ℝ)),
      IsOpen Q ∧ IsOpen V ∧ theta0 ∈ Q ∧ (zStar, muStar) ∈ V ∧ nu theta0 = (zStar, muStar) ∧
      (∀ theta ∈ Q, nu theta ∈ V) ∧
      (∀ theta ∈ Q, ∀ nu' ∈ V, convexKKTResidualMap F0 F (theta, nu') = 0 ↔ nu' = nu theta) ∧
      (∀ theta ∈ Q,
        (∀ i : Fin m, F i (nu theta).1 theta ≤ 0) ∧
        (∀ i : Fin m, 0 ≤ (nu theta).2 i) ∧
        convexKKTResidualMap F0 F (theta, nu theta) = 0 ∧
        IsMinOn (fun z ↦ F0 z theta) {z | ∀ i : Fin m, F i z theta ≤ 0} (nu theta).1) ∧
      ContDiffOn ℝ (1 : ℕ∞ω) nu Q ∧
      (∀ theta ∈ Q, HasStrictFDerivAt nu
        (-(fderiv ℝ (convexKKTResidualMap F0 F) (theta, nu theta) ∘L
            ContinuousLinearMap.inr ℝ ETheta (EuclideanSpace ℝ (Fin n) × (Fin m → ℝ))).inverse ∘L
          (fderiv ℝ (convexKKTResidualMap F0 F) (theta, nu theta) ∘L
            ContinuousLinearMap.inl ℝ ETheta (EuclideanSpace ℝ (Fin n) × (Fin m → ℝ)))) theta) := by
  obtain ⟨Q0, V, nu, hQ0_open, hV_open, htheta0_Q0, hnuStar_V, hnu0, hnu_V, hUniq, hG0,
    hnu_cdOn, hnu_cd, _, hnu_deriv⟩ :=
    exists_implicit_kkt_localization hG_cd (by decide) hZero hInv
  have hnu_cont : ContinuousAt nu theta0 := hnu_cd.continuousAt
  have hSign : ∀ i : Fin m,
      ∀ᶠ theta in 𝓝 theta0,
        (0 < (nu theta).2 i ∧ F i (nu theta).1 theta ≤ 0) ∨
        ((nu theta).2 i = 0 ∧ F i (nu theta).1 theta < 0) := by
    intro i
    have hcomp0 : muStar i * F i zStar theta0 = 0 := by
      have h := congr_fun (congr_arg Prod.snd hZero) i
      simpa [convexKKTResidualMap_def] using h
    have hnot := holdsStrictComplementarity_iff.mp hSC i
    have hEvG : ∀ᶠ theta in 𝓝 theta0, convexKKTResidualMap F0 F (theta, nu theta) = 0 :=
      Filter.eventually_of_mem (hQ0_open.mem_nhds htheta0_Q0) hG0
    rcases mul_eq_zero.mp hcomp0 with hmu0 | hF0_eq
    · have hFi_lt : F i zStar theta0 < 0 :=
        lt_of_le_of_ne (hPrimal i) fun h0 ↦ hnot ⟨hmu0, h0⟩
      have hEvF : ∀ᶠ theta in 𝓝 theta0, F i (nu theta).1 theta < 0 := by
        have hpair : Filter.Tendsto (fun theta ↦ ((nu theta).1, theta))
            (𝓝 theta0) (𝓝 (zStar, theta0)) := by
          have h1 : ContinuousAt (fun theta ↦ ((nu theta).1, theta)) theta0 :=
            (continuous_fst.continuousAt.comp hnu_cont).prodMk continuousAt_id
          have h2 : ((nu theta0).1, theta0) = (zStar, theta0) := by rw [hnu0]
          rw [← h2]
          exact h1.tendsto
        have hcomp_t : Filter.Tendsto (fun theta ↦ F i (nu theta).1 theta)
            (𝓝 theta0) (𝓝 (F i zStar theta0)) := (hF_cont i).tendsto.comp hpair
        exact hcomp_t.eventually (isOpen_Iio.mem_nhds hFi_lt)
      filter_upwards [hEvG, hEvF] with theta hGt hFt
      have hmul : (nu theta).2 i * F i (nu theta).1 theta = 0 := by
        simpa [convexKKTResidualMap_def] using congr_fun (congr_arg Prod.snd hGt) i
      exact Or.inr ⟨(mul_eq_zero.mp hmul).resolve_right hFt.ne, hFt⟩
    · have hmu_pos : 0 < muStar i :=
        lt_of_le_of_ne (hDual i) fun h0 ↦ hnot ⟨h0.symm, hF0_eq⟩
      have hEvMu : ∀ᶠ theta in 𝓝 theta0, 0 < (nu theta).2 i := by
        have hmu_cont : ContinuousAt (fun theta ↦ (nu theta).2 i) theta0 :=
          (continuous_apply i).continuousAt.comp (continuous_snd.continuousAt.comp hnu_cont)
        exact hmu_cont.eventually (isOpen_Ioi.mem_nhds (by simpa [hnu0] using hmu_pos))
      filter_upwards [hEvG, hEvMu] with theta hGt hMut
      have hmul : (nu theta).2 i * F i (nu theta).1 theta = 0 := by
        simpa [convexKKTResidualMap_def] using congr_fun (congr_arg Prod.snd hGt) i
      exact Or.inl ⟨hMut, ((mul_eq_zero.mp hmul).resolve_left hMut.ne').le⟩
  have hAll : ∀ᶠ theta in 𝓝 theta0,
      theta ∈ Q0 ∧
      convexKKTResidualMap F0 F (theta, nu theta) = 0 ∧
      ∀ i : Fin m, F i (nu theta).1 theta ≤ 0 ∧ 0 ≤ (nu theta).2 i := by
    have hAllSign : ∀ᶠ theta in 𝓝 theta0,
        ∀ i : Fin m, (0 < (nu theta).2 i ∧ F i (nu theta).1 theta ≤ 0) ∨
          ((nu theta).2 i = 0 ∧ F i (nu theta).1 theta < 0) :=
      Filter.eventually_all.mpr hSign
    filter_upwards [hQ0_open.mem_nhds htheta0_Q0, hAllSign] with theta hQ0t hSt
    refine ⟨hQ0t, hG0 theta hQ0t, fun i ↦ ?_⟩
    rcases hSt i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h2, h1.le⟩
    · exact ⟨h2.le, h1.symm.le⟩
  rcases _root_.eventually_nhds_iff.mp hAll with ⟨Q, hQ_prop, hQ_open, htheta0_Q⟩
  have hQ_sub : Q ⊆ Q0 := fun theta ht ↦ (hQ_prop theta ht).1
  refine ⟨Q, V, nu, hQ_open, hV_open, htheta0_Q, hnuStar_V, hnu0,
    fun theta ht ↦ hnu_V theta (hQ_sub ht),
    fun theta ht ↦ hUniq theta (hQ_sub ht),
    fun theta ht ↦ ?_,
    hnu_cdOn.mono hQ_sub,
    fun theta ht ↦ hnu_deriv theta (hQ_sub ht)⟩
  rcases hQ_prop theta ht with ⟨_, hGt, hFeasDual⟩
  refine ⟨fun i ↦ (hFeasDual i).1, fun i ↦ (hFeasDual i).2, hGt, ?_⟩
  have hkkt : Optimization.IsStdKKT Set.univ (fun z ↦ F0 z theta) (fun i z ↦ F i z theta)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 0)) 0
      (nu theta).1 (nu theta).2 0 := by
    rw [Optimization.isStdKKT_iff]
    refine ⟨Set.mem_univ _, by simp, fun i ↦ (hFeasDual i).1, fun i ↦ (hFeasDual i).2,
      fun i ↦ by simpa [convexKKTResidualMap_def] using congr_fun (congr_arg Prod.snd hGt) i, ?_⟩
    simpa [convexKKTResidualMap_def] using congr_arg Prod.fst hGt
  have hmin := hkkt.isMinOn (hF0_conv theta) (fun i ↦ hF_conv i theta)
    (hF0_diff (nu theta).1 theta) (fun i ↦ hF_diff i (nu theta).1 theta)
  intro y hy
  exact hmin (Optimization.mem_stdConvexFeasibleSet_iff.mpr
    (Optimization.isStdConvexFeasible_iff.mpr ⟨Set.mem_univ _, hy, by simp⟩))

/-- Matrix form of the implicit sensitivity Jacobian formula (`\label{eq:barratt_equation}`,
`root.tex:339-340`). -/
theorem barratt_jacobian_matrix_eq {d m p : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin m) (Fin d) ℝ) (muStar Fval : Fin m → ℝ)
    (dGradL_dTheta : Matrix (Fin d) (Fin p) ℝ) (dF_dTheta : Matrix (Fin m) (Fin p) ℝ)
    (dNu_dTheta : Matrix (Fin d ⊕ Fin m) (Fin p) ℝ)
    (hUnit : IsUnit (kktJacobianNu A B muStar Fval)) :
    kktJacobianNu A B muStar Fval * dNu_dTheta +
        kktJacobianTheta dGradL_dTheta dF_dTheta muStar = 0 ↔
      dNu_dTheta =
        -(kktJacobianNu A B muStar Fval)⁻¹ *
          kktJacobianTheta dGradL_dTheta dF_dTheta muStar := by
  set Jnu := kktJacobianNu A B muStar Fval
  set Jth := kktJacobianTheta dGradL_dTheta dF_dTheta muStar
  have hDet : IsUnit Jnu.det := (isUnit_iff_isUnit_det _).mp hUnit
  constructor
  · intro h
    calc
      dNu_dTheta = Jnu⁻¹ * (Jnu * dNu_dTheta) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hDet, Matrix.one_mul]
      _ = -Jnu⁻¹ * Jth := by
        rw [eq_neg_of_add_eq_zero_left h, Matrix.mul_neg, Matrix.neg_mul]
  · intro h
    rw [h, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hDet, Matrix.one_mul, neg_add_cancel]

/-! ## 3. Lemma 7: Strict Complementarity Under Disjoint Overapproximations (`root.tex:349-352`) -/

/-- Action of `distDiffHessianBlock N` on the stacked vector $(\bm z_E, \bm z_j)$
(`root.tex:644`). -/
theorem distDiffHessianBlock_mulVec_sumElim {N : ℕ} (zE zj : Fin N → ℝ) :
    distDiffHessianBlock N *ᵥ Sum.elim zE zj = Sum.elim (zE - zj) (zj - zE) := by
  ext (i | i)
  · simp [distDiffHessianBlock_def, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec,
      Matrix.one_mulVec, sub_eq_add_neg]
  · simp [distDiffHessianBlock_def, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec,
      Matrix.one_mulVec, sub_eq_add_neg, add_comm]

/-- Equivalence between the block KKT stationarity equation
(`\label{eq:Lagrangian_f_gradient_term}`, `root.tex:644`) and the pair of component stationarity
equations. -/
theorem distDiffHessianBlock_mulVec_eq_neg_smul_iff {N : ℕ}
    (zEStar zjStar gradFE gradFj : EuclideanSpace ℝ (Fin N)) (mu1 mu2 : ℝ) :
    Sum.elim (-(mu1 • gradFE)).ofLp (-(mu2 • gradFj)).ofLp =
        distDiffHessianBlock N *ᵥ Sum.elim zEStar.ofLp zjStar.ofLp ↔
      (zEStar - zjStar) + mu1 • gradFE = 0 ∧ (zjStar - zEStar) + mu2 • gradFj = 0 := by
  rw [distDiffHessianBlock_mulVec_sumElim]
  constructor
  · intro h
    refine ⟨?_, ?_⟩ <;> ext i
    · have hi := congr_fun h (Sum.inl i)
      simp only [Sum.elim_inl, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Pi.sub_apply,
        PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply] at hi ⊢
      linarith
    · have hi := congr_fun h (Sum.inr i)
      simp only [Sum.elim_inr, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Pi.sub_apply,
        PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply] at hi ⊢
      linarith
  · rintro ⟨h1, h2⟩
    ext (i | i)
    · have hi := congr_fun (congr_arg WithLp.ofLp h1) i
      simp only [Sum.elim_inl, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Pi.sub_apply,
        PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply] at hi ⊢
      linarith
    · have hi := congr_fun (congr_arg WithLp.ofLp h2) i
      simp only [Sum.elim_inr, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Pi.sub_apply,
        PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply] at hi ⊢
      linarith

/-- From the proof of Lemma 7 (`\label{lem:strict_complementarity_holds}`, `root.tex:636-649`) and
Theorem 2 (`root.tex:403`): under disjoint overapproximations and KKT stationarity,
$\bm z_E^* \neq \bm z_j^*$, $\mu_1^*, \mu_2^* > 0$, and both constraint gradients are nonzero. -/
theorem mu_pos_and_grad_ne_zero_of_kkt_disjoint {N ME Mj nFE nFj : ℕ}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    {zEStar zjStar gradFE gradFj : EuclideanSpace ℝ (Fin N)} {mu1 mu2 : ℝ}
    (hzE : zEStar ∈ lseOverapproxSet FE ε lamE) (hzj : zjStar ∈ lseOverapproxSet Fj ε lamj)
    (hDisj : Disjoint (lseOverapproxSet FE ε lamE) (lseOverapproxSet Fj ε lamj))
    (hmu1 : 0 ≤ mu1) (hmu2 : 0 ≤ mu2)
    (hStat1 : (zEStar - zjStar) + mu1 • gradFE = 0)
    (hStat2 : (zjStar - zEStar) + mu2 • gradFj = 0) :
    zEStar ≠ zjStar ∧ 0 < mu1 ∧ 0 < mu2 ∧ gradFE ≠ 0 ∧ gradFj ≠ 0 := by
  have hne : zEStar ≠ zjStar := fun hEq ↦ Set.disjoint_left.mp hDisj hzE (hEq ▸ hzj)
  have hmu1_ne : mu1 ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (by simpa [h0] using hStat1))
  have hmu2_ne : mu2 ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (by simpa [h0] using hStat2)).symm
  have hgradE_ne : gradFE ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (by simpa [h0] using hStat1))
  have hgradj_ne : gradFj ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (by simpa [h0] using hStat2)).symm
  exact ⟨hne, lt_of_le_of_ne hmu1 hmu1_ne.symm, lt_of_le_of_ne hmu2 hmu2_ne.symm,
    hgradE_ne, hgradj_ne⟩

/-- Algebraic form of Lemma 7 (`\label{lem:strict_complementarity_holds}`, `root.tex:349-352`). -/
theorem holdsStrictComplementarity_of_disjoint_overapprox {N ME Mj nFE nFj : ℕ}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    {zEStar zjStar gradFE gradFj : EuclideanSpace ℝ (Fin N)}
    {mu1 mu2 : ℝ} (Fval : Fin 2 → ℝ)
    (hzE : zEStar ∈ lseOverapproxSet FE ε lamE) (hzj : zjStar ∈ lseOverapproxSet Fj ε lamj)
    (hDisj : Disjoint (lseOverapproxSet FE ε lamE) (lseOverapproxSet Fj ε lamj))
    (hmu1 : 0 ≤ mu1) (hmu2 : 0 ≤ mu2)
    (hStat1 : (zEStar - zjStar) + mu1 • gradFE = 0)
    (hStat2 : (zjStar - zEStar) + mu2 • gradFj = 0) :
    HoldsStrictComplementarity ![mu1, mu2] Fval := by
  obtain ⟨_, hmu1_pos, hmu2_pos, _, _⟩ :=
    mu_pos_and_grad_ne_zero_of_kkt_disjoint hzE hzj hDisj hmu1 hmu2 hStat1 hStat2
  rw [holdsStrictComplementarity_iff]
  intro i ⟨hmu_zero, _⟩
  fin_cases i
  · exact hmu1_pos.ne' (by simpa using hmu_zero)
  · exact hmu2_pos.ne' (by simpa using hmu_zero)

/-- Disjointness of two nonempty subsets of $\mathbb{R}^N$ forces $0 < N$. -/
theorem dim_pos_of_disjoint_standardConditions {N ME Mj nFE nFj : ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {Sbarj : EuclideanSpace ℝ (Fin Mj) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} (hε : 0 < ε) {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    (hStdE : SatisfiesStandardConditions SE FE)
    (hStdj : SatisfiesStandardConditions Sbarj Fj)
    (hDisj : Disjoint (lseOverapproxSet FE ε lamE) (lseOverapproxSet Fj ε lamj)) :
    0 < N := by
  by_contra hN
  have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
  subst hN0
  obtain ⟨xE, hxE⟩ := hStdE.interior_nonempty lamE
  obtain ⟨xj, hxj⟩ := hStdj.interior_nonempty lamj
  have hEq : xE = xj := by ext i; exact Fin.elim0 i
  have hE_mem : xE ∈ lseOverapproxSet FE ε lamE :=
    paramSublevelSet_subset_lseOverapproxSet FE hε lamE
      (by rw [← hStdE.set_eq lamE]; exact interior_subset hxE)
  have hj_mem : xE ∈ lseOverapproxSet Fj ε lamj := by
    rw [hEq]
    exact paramSublevelSet_subset_lseOverapproxSet Fj hε lamj
      (by rw [← hStdj.set_eq lamj]; exact interior_subset hxj)
  exact Set.disjoint_left.mp hDisj hE_mem hj_mem

private def pairSumEquiv (N : ℕ) :
    EuclideanSpace ℝ (Fin N ⊕ Fin N) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) where
  toFun z := (WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i)),
    WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inr i)))
  invFun p := WithLp.toLp 2 (Sum.elim p.1.ofLp p.2.ofLp)
  map_add' _ _ := by ext i <;> rfl
  map_smul' _ _ := by ext i <;> rfl
  left_inv z := by ext (i | i) <;> rfl
  right_inv p := by ext i <;> rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl i)).continuous)
    · exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i)).continuous)
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
    cases k with
    | inl i => exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp continuous_fst
    | inr i => exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp continuous_snd

private lemma pairSumEquiv_inner {N : ℕ} (x y : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    ⟪x, y⟫ = ⟪(pairSumEquiv N x).1, (pairSumEquiv N y).1⟫ +
      ⟪(pairSumEquiv N x).2, (pairSumEquiv N y).2⟫ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, pairSumEquiv]

private lemma differentiableAt_egoLseConstraint {N M' nF : ℕ}
    {S : EuclideanSpace ℝ (Fin M') → Set (EuclideanSpace ℝ (Fin N))}
    {F : Fin nF → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M') → ℝ}
    (ε : ℝ) (lam' : EuclideanSpace ℝ (Fin M'))
    (hStd : SatisfiesStandardConditions S F) (z : EuclideanSpace ℝ (Fin N)) :
    DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin N) ↦ egoLseConstraint F ε w lam') z := by
  have hcd_F : ∀ i : Fin nF, ContDiff ℝ (2 : ℕ∞ω) (fun w : EuclideanSpace ℝ (Fin N) ↦ F i w lam') :=
    fun i ↦ hStd.contDiff_x_two i lam'
  let e : (Fin nF → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin nF) :=
    (EuclideanSpace.equiv (Fin nF) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hfun : (fun w : EuclideanSpace ℝ (Fin N) ↦ egoLseConstraint F ε w lam') =
      fun w ↦ (fun y : EuclideanSpace ℝ (Fin nF) ↦ lseEpsPlus ε y.ofLp)
        (e (fun i ↦ F i w lam')) - Real.log ((nF : ℝ) + 1) / ε := by
    ext w; exact egoLseConstraint_def F ε w lam'
  rw [hfun]
  have hcd : ContDiff ℝ (2 : ℕ∞ω) (fun w : EuclideanSpace ℝ (Fin N) ↦
      (fun y : EuclideanSpace ℝ (Fin nF) ↦ lseEpsPlus ε y.ofLp) (e (fun i ↦ F i w lam')) -
        Real.log ((nF : ℝ) + 1) / ε) :=
    (((contDiff_lseEpsPlus_euclidean ε).of_le (by simp)).comp
      (e.contDiff.comp (contDiff_pi.mpr hcd_F))).sub contDiff_const
  exact (hcd.differentiable (by decide)).differentiableAt

/-- **End-to-end Lemma 7** (`\label{lem:strict_complementarity_holds}`, `root.tex:349-352`,
proof `root.tex:636-649`): under Definition 2 (`SatisfiesStandardConditions`), Assumption 3
(`HasFullColumnRank`), $\epsilon > 0$, and disjoint overapproximations
$(S_E)_\epsilon^+(\bm \lambda_E) \cap (\overline{S}_j)_\epsilon^+(\bm \lambda_j) = \emptyset$,
for any optimal pair $(\bm z_E^*, \bm z_j^*)$ of Problem `\eqref{eq:LSE_min_dist_func}` there
exist Lagrange multipliers $\mu_1^*, \mu_2^* > 0$ such that both constraints are active, the
actual KKT residual `lseDistKKTMap` vanishes, and strict complementarity holds. -/
theorem exists_kkt_strictComplementarity_of_standardConditions {N ME Mj nFE nFj : ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {Sbarj : EuclideanSpace ℝ (Fin Mj) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} (hε : 0 < ε)
    {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    {zEStar zjStar : EuclideanSpace ℝ (Fin N)}
    (hStdE : SatisfiesStandardConditions SE FE)
    (hStdj : SatisfiesStandardConditions Sbarj Fj)
    (hRankE : ∀ x : EuclideanSpace ℝ (Fin N), HasFullColumnRank (spatialJacobianMatrix FE x lamE))
    (hRankj : ∀ x : EuclideanSpace ℝ (Fin N), HasFullColumnRank (spatialJacobianMatrix Fj x lamj))
    (hDisj : Disjoint (lseOverapproxSet FE ε lamE) (lseOverapproxSet Fj ε lamj))
    (hOpt : IsLseDistOptimalPair FE Fj ε lamE lamj zEStar zjStar) :
    ∃ mu1 mu2 : ℝ,
      0 < mu1 ∧ 0 < mu2 ∧
      egoLseConstraint FE ε zEStar lamE = 0 ∧
      unsafeLseConstraint Fj ε zjStar lamj = 0 ∧
      lseDistKKTMap FE Fj ε ((lamE, lamj), ((zEStar, zjStar), ![mu1, mu2])) = 0 ∧
      HoldsStrictComplementarity ![mu1, mu2]
        ![egoLseConstraint FE ε zEStar lamE, unsafeLseConstraint Fj ε zjStar lamj] := by
  have hN : 0 < N := dim_pos_of_disjoint_standardConditions hε hStdE hStdj hDisj
  let e := pairSumEquiv N
  let fObj : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ := fun z ↦ halfNormSubSq (e z).1 (e z).2
  let gCon : Fin 2 → EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ :=
    ![fun z ↦ egoLseConstraint FE ε (e z).1 lamE,
      fun z ↦ unsafeLseConstraint Fj ε (e z).2 lamj]
  let zStar : EuclideanSpace ℝ (Fin N ⊕ Fin N) := e.symm (zEStar, zjStar)
  have hzStar_e : e zStar = (zEStar, zjStar) := e.apply_symm_apply (zEStar, zjStar)
  have hfObj_conv : ConvexOn ℝ Set.univ fObj := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hmap : e (a • x + b • y) = a • e x + b • e y := by simp
    change halfNormSubSq (e (a • x + b • y)).1 (e (a • x + b • y)).2 ≤ _
    rw [hmap]
    exact (convexOn_halfNormSubSq N).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hgCon_conv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (gCon i) := by
    intro i; fin_cases i
    · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have h1 : (e (a • x + b • y)).1 = a • (e x).1 + b • (e y).1 := by simp
      change egoLseConstraint FE ε (e (a • x + b • y)).1 lamE ≤ _
      rw [h1]
      exact (convexOn_egoLseConstraint hε (fun k ↦ hStdE.convex_fun k lamE)).2
        (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have h2 : (e (a • x + b • y)).2 = a • (e x).2 + b • (e y).2 := by simp
      change unsafeLseConstraint Fj ε (e (a • x + b • y)).2 lamj ≤ _
      rw [h2]
      exact (convexOn_unsafeLseConstraint hε (fun k ↦ hStdj.convex_fun k lamj)).2
        (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  let p1 : EuclideanSpace ℝ (Fin N ⊕ Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))).comp
      e.toContinuousLinearMap
  let p2 : EuclideanSpace ℝ (Fin N ⊕ Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))).comp
      e.toContinuousLinearMap
  let D : EuclideanSpace ℝ (Fin N ⊕ Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := p1 - p2
  have hfObj_fderiv : HasFDerivAt fObj ((innerSL ℝ (zEStar - zjStar)).comp D) zStar := by
    have hD : HasFDerivAt (fun z ↦ (e z).1 - (e z).2) D zStar := D.hasFDerivAt
    have hinner := (hD.inner ℝ hD).const_smul (2 : ℝ)⁻¹
    have hfun : ((2 : ℝ)⁻¹ • fun t ↦ ⟪(e t).1 - (e t).2, (e t).1 - (e t).2⟫) = fObj := by
      ext z; simp [fObj]
    rw [hfun] at hinner
    refine hinner.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, innerSL_apply_apply, D, p1, p2, sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
      hzStar_e, real_inner_comm (zEStar - zjStar), smul_eq_mul]
    ring
  have hfObj_grad : gradient fObj zStar = e.symm (zEStar - zjStar, zjStar - zEStar) := by
    apply ext_inner_right ℝ
    intro v
    rw [gradient, InnerProductSpace.toDual_symm_apply, hfObj_fderiv.fderiv, pairSumEquiv_inner]
    change _ = ⟪(e (e.symm (zEStar - zjStar, zjStar - zEStar))).1, (e v).1⟫ +
      ⟪(e (e.symm (zEStar - zjStar, zjStar - zEStar))).2, (e v).2⟫
    simp only [ContinuousLinearMap.comp_apply, sub_apply, D, p1, p2,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
      innerSL_apply_apply, e.apply_symm_apply, inner_sub_right,
      show zjStar - zEStar = -(zEStar - zjStar) by abel, inner_neg_left]
    ring
  have hDiffE : DifferentiableAt ℝ (fun z ↦ egoLseConstraint FE ε z lamE) zEStar :=
    differentiableAt_egoLseConstraint ε lamE hStdE zEStar
  have hDiffj : DifferentiableAt ℝ (fun z ↦ unsafeLseConstraint Fj ε z lamj) zjStar := by
    simpa only [unsafeLseConstraint_eq_egoLseConstraint] using
      differentiableAt_egoLseConstraint ε lamj hStdj zjStar
  have hg0_fderiv : HasFDerivAt (gCon 0)
      ((fderiv ℝ (fun z ↦ egoLseConstraint FE ε z lamE) zEStar).comp p1) zStar := by
    have h := (show HasFDerivAt (fun z ↦ egoLseConstraint FE ε z lamE)
        (fderiv ℝ (fun z ↦ egoLseConstraint FE ε z lamE) zEStar) (p1 zStar) from by
        simpa [p1, hzStar_e] using hDiffE.hasFDerivAt).comp zStar (p1.hasFDerivAt (x := zStar))
    exact h
  have hg1_fderiv : HasFDerivAt (gCon 1)
      ((fderiv ℝ (fun z ↦ unsafeLseConstraint Fj ε z lamj) zjStar).comp p2) zStar := by
    have h := (show HasFDerivAt (fun z ↦ unsafeLseConstraint Fj ε z lamj)
        (fderiv ℝ (fun z ↦ unsafeLseConstraint Fj ε z lamj) zjStar) (p2 zStar) from by
        simpa [p2, hzStar_e] using hDiffj.hasFDerivAt).comp zStar (p2.hasFDerivAt (x := zStar))
    exact h
  have hg0_grad : gradient (gCon 0) zStar =
      e.symm (gradient (fun z ↦ egoLseConstraint FE ε z lamE) zEStar, 0) := by
    apply ext_inner_right ℝ
    intro v
    rw [gradient, InnerProductSpace.toDual_symm_apply, hg0_fderiv.fderiv, pairSumEquiv_inner]
    change _ = ⟪(e (e.symm (gradient (fun z ↦ egoLseConstraint FE ε z lamE) zEStar, 0))).1,
        (e v).1⟫ +
      ⟪(e (e.symm (gradient (fun z ↦ egoLseConstraint FE ε z lamE) zEStar, 0))).2, (e v).2⟫
    simp only [e.apply_symm_apply, inner_zero_left, add_zero, ContinuousLinearMap.comp_apply, p1,
      ContinuousLinearMap.coe_fst', ContinuousLinearEquiv.coe_coe]
    rw [← InnerProductSpace.toDual_symm_apply, ← gradient]
  have hg1_grad : gradient (gCon 1) zStar =
      e.symm (0, gradient (fun z ↦ unsafeLseConstraint Fj ε z lamj) zjStar) := by
    apply ext_inner_right ℝ
    intro v
    rw [gradient, InnerProductSpace.toDual_symm_apply, hg1_fderiv.fderiv, pairSumEquiv_inner]
    change _ = ⟪(e (e.symm (0, gradient (fun z ↦ unsafeLseConstraint Fj ε z lamj) zjStar))).1,
        (e v).1⟫ +
      ⟪(e (e.symm (0, gradient (fun z ↦ unsafeLseConstraint Fj ε z lamj) zjStar))).2, (e v).2⟫
    simp only [e.apply_symm_apply, inner_zero_left, zero_add, ContinuousLinearMap.comp_apply, p2,
      ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe]
    rw [← InnerProductSpace.toDual_symm_apply, ← gradient]
  obtain ⟨xE0, hxE0⟩ :=
    exists_lseEpsPlus_lt_log_succ_div_eps_of_standard hN hε lamE hStdE hRankE
  obtain ⟨xj0, hxj0⟩ :=
    exists_lseEpsPlus_lt_log_succ_div_eps_of_standard hN hε lamj hStdj hRankj
  have hSlater : Optimization.HasStdSlater Set.univ gCon
      (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N) →L[ℝ] EuclideanSpace ℝ (Fin 0)) 0 := by
    rw [Optimization.hasStdSlater_iff]
    refine ⟨e.symm (xE0, xj0), Set.mem_univ _, fun i ↦ ?_, by simp⟩
    fin_cases i
    · simpa [gCon, e.apply_symm_apply, egoLseConstraint_def, sub_neg] using hxE0
    · simpa [gCon, e.apply_symm_apply, unsafeLseConstraint_def, sub_neg] using hxj0
  have hFeas : Optimization.IsStdConvexFeasible Set.univ gCon
      (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N) →L[ℝ] EuclideanSpace ℝ (Fin 0)) 0 zStar := by
    rw [Optimization.isStdConvexFeasible_iff]
    rcases mem_lseDistFeasibleSet_iff.mp (isLseDistOptimalPair_iff.mp hOpt).1 with ⟨hzE, hzj⟩
    refine ⟨Set.mem_univ _, fun i ↦ ?_, by simp⟩
    fin_cases i
    · simpa [gCon, hzStar_e, egoLseConstraint_nonpos_iff] using hzE
    · simpa [gCon, hzStar_e, unsafeLseConstraint_nonpos_iff] using hzj
  have hMin : IsMinOn fObj (Optimization.stdConvexFeasibleSet Set.univ gCon
      (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N) →L[ℝ] EuclideanSpace ℝ (Fin 0)) 0) zStar := by
    intro y hy
    rw [Optimization.mem_stdConvexFeasibleSet_iff, Optimization.isStdConvexFeasible_iff] at hy
    have hy_feas : e y ∈ lseDistFeasibleSet FE Fj ε lamE lamj := by
      rw [mem_lseDistFeasibleSet_iff, ← egoLseConstraint_nonpos_iff,
        ← unsafeLseConstraint_nonpos_iff]
      exact ⟨by simpa [gCon] using hy.2.1 0, by simpa [gCon] using hy.2.1 1⟩
    change halfNormSubSq (e zStar).1 (e zStar).2 ≤ halfNormSubSq (e y).1 (e y).2
    rw [hzStar_e]
    exact (isLseDistOptimalPair_iff.mp hOpt).2 (e y) hy_feas
  have hgCon_diff : ∀ i : Fin 2, DifferentiableAt ℝ (gCon i) zStar := fun i ↦ by
    fin_cases i
    · exact hg0_fderiv.differentiableAt
    · exact hg1_fderiv.differentiableAt
  obtain ⟨lam, _, hkkt⟩ := Optimization.exists_isStdKKT_univ_of_isMinOn_of_hasStdSlater
    hfObj_conv hgCon_conv hfObj_fderiv.differentiableAt hgCon_diff hSlater hFeas hMin
  have hstat := hkkt.stationarity
  simp only [Fin.sum_univ_two, hfObj_grad, hg0_grad, hg1_grad, map_zero] at hstat
  have hstat_pair := congr_arg e hstat
  simp only [map_add, map_smul, map_zero, e.apply_symm_apply] at hstat_pair
  have hStat1 : (zEStar - zjStar) +
      lam 0 • gradient (fun z ↦ egoLseConstraint FE ε z lamE) zEStar = 0 := by
    have h1 := congr_arg Prod.fst hstat_pair
    simpa using h1
  have hStat2 : (zjStar - zEStar) +
      lam 1 • gradient (fun z ↦ unsafeLseConstraint Fj ε z lamj) zjStar = 0 := by
    have h2 := congr_arg Prod.snd hstat_pair
    simpa using h2
  rcases mem_lseDistFeasibleSet_iff.mp (isLseDistOptimalPair_iff.mp hOpt).1 with ⟨hzE, hzj⟩
  obtain ⟨_, hmu1_pos, hmu2_pos, _, _⟩ :=
    mu_pos_and_grad_ne_zero_of_kkt_disjoint hzE hzj hDisj (hkkt.lam_nonneg 0) (hkkt.lam_nonneg 1)
      hStat1 hStat2
  have hContE : ∀ i : Fin nFE, Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦ FE i z lamE) :=
    fun i ↦ ((hStdE.contDiff_fun i).comp (contDiff_id.prodMk contDiff_const)).continuous
  have hContj : ∀ k : Fin nFj, Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦ Fj k z lamj) :=
    fun k ↦ ((hStdj.contDiff_fun k).comp (contDiff_id.prodMk contDiff_const)).continuous
  have hActE := egoLseConstraint_active_of_isLseDistOptimalPair hContE hDisj hOpt
  have hActj := unsafeLseConstraint_active_of_isLseDistOptimalPair hContj hDisj hOpt
  refine ⟨lam 0, lam 1, hmu1_pos, hmu2_pos, hActE, hActj, ?_, ?_⟩
  · rw [lseDistKKTMap_def]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp [hStat1]
    · simp [hStat2]
    · ext i; fin_cases i <;> simp [hActE, hActj]
  · exact holdsStrictComplementarity_of_disjoint_overapprox _ hzE hzj hDisj
      (hkkt.lam_nonneg 0) (hkkt.lam_nonneg 1) hStat1 hStat2

/-- First-order gradient inequality for a convex function $g : E \to \mathbb{R}$:
$D g(x)(y - x) \le g(y) - g(x)$. -/
theorem fderiv_apply_sub_le_sub_of_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x y : E} (hg : ConvexOn ℝ Set.univ g) (hdiff : DifferentiableAt ℝ g x) :
    fderiv ℝ g x (y - x) ≤ g y - g x := by
  let φ : ℝ → ℝ := fun t ↦ g (x + t • (y - x))
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hφ : HasDerivAt φ (fderiv ℝ g x (y - x)) 0 := by
    have hdiff0 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • (y - x)) := by
      simpa using hdiff.hasFDerivAt
    have hcomp := (hdiff0.comp (0 : ℝ) hline.hasFDerivAt).hasDerivAt
    simpa only [φ, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hcomp
  have htend : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0))
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ g x (y - x))) := by
    have ht := (hasDerivAt_iff_tendsto_slope.mp hφ).mono_left
      (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt ht)
    have hfun : slope φ 0 = fun t : ℝ ↦ t⁻¹ * (φ t - φ 0) := by
      ext t; simp [slope_def_field, div_eq_inv_mul]
    rwa [hfun] at ht
  have hEv : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ * (φ t - φ 0) ≤ g y - g x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hpt : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have hconv := hg.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr ht1.le) ht0.le (by ring)
    have hle : φ t - φ 0 ≤ t * (g y - g x) := by
      simp only [φ, zero_smul, add_zero, hpt, smul_eq_mul] at hconv ⊢
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht0.le)
    rwa [inv_mul_cancel_left₀ ht0.ne'] at hmul
  exact le_of_tendsto htend hEv

/-- **Counterexample to Literal Lemma 7** (`\label{lem:strict_complementarity_holds}`,
`root.tex:349-352`, `README.md#formalization-notes` §2): when only the unapproximated sets
$S_E(\bm \lambda_E)$ and
$\overline{S}_j(\bm \lambda_j)$ are disjoint (while their $\epsilon$-overapproximations overlap),
there exists an optimal pair $(\bm z^*, \bm z^*)$ for Problem `\eqref{eq:LSE_min_dist_func}` that
admits KKT multipliers $\bm \mu = (0, 0)$ (so `lseDistKKTMap = 0`) yet no KKT multiplier $\bm \mu$
at $(\bm z^*, \bm z^*)$ satisfies strict complementarity (`HoldsStrictComplementarity`). -/
theorem not_strictComplementarity_of_disjoint_orig_only :
    ∃ (FE : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Fj : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (lamE lamj : EuclideanSpace ℝ (Fin 1)) (ε : ℝ)
      (zStar : EuclideanSpace ℝ (Fin 1)),
      0 < ε ∧
      SatisfiesStandardConditions (paramSublevelSet FE) FE ∧
      SatisfiesStandardConditions (paramSublevelSet Fj) Fj ∧
      (∀ x lam, HasFullColumnRank (spatialJacobianMatrix FE x lam)) ∧
      (∀ x lam, HasFullColumnRank (spatialJacobianMatrix Fj x lam)) ∧
      Disjoint (paramSublevelSet FE lamE) (paramSublevelSet Fj lamj) ∧
      IsLseDistOptimalPair FE Fj ε lamE lamj zStar zStar ∧
      lseDistKKTMap FE Fj ε ((lamE, lamj), ((zStar, zStar), ![0, 0])) = 0 ∧
      ∀ mu : Fin 2 → ℝ,
        lseDistKKTMap FE Fj ε ((lamE, lamj), ((zStar, zStar), mu)) = 0 →
          ¬ HoldsStrictComplementarity mu
            ![egoLseConstraint FE ε zStar lamE, unsafeLseConstraint Fj ε zStar lamj] := by
  obtain ⟨FE, Fj, lamE, lamj, ε, z1, _, hε, hStdE, hStdj, hRankE, hRankj, hDisjOrig,
    hOpt1, _, _⟩ := not_unique_lseDistOptimalPair_of_disjoint_orig_only
  let K : Set (EuclideanSpace ℝ (Fin 1)) :=
    lseOverapproxSet FE ε lamE ∩ lseOverapproxSet Fj ε lamj
  have hK_comp : IsCompact K :=
    (isCompact_lseOverapproxSet_of_standardConditions hε lamE hStdE).inter
      (isCompact_lseOverapproxSet_of_standardConditions hε lamj hStdj)
  have hK_ne : K.Nonempty := by
    rcases mem_lseDistFeasibleSet_iff.mp (isLseDistOptimalPair_iff.mp hOpt1).1 with ⟨hE, hj⟩
    exact ⟨z1, hE, hj⟩
  have hproj_cont : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous
  obtain ⟨zB, hzB_mem, hzB_max⟩ := hK_comp.exists_isMaxOn hK_ne hproj_cont.continuousOn
  have hOptB : IsLseDistOptimalPair FE Fj ε lamE lamj zB zB := by
    rw [isLseDistOptimalPair_iff]
    refine ⟨mem_lseDistFeasibleSet_iff.mpr hzB_mem, fun p _ ↦ ?_⟩
    rw [halfNormSubSq_self]; exact halfNormSubSq_nonneg p.1 p.2
  have hZero0 : lseDistKKTMap FE Fj ε ((lamE, lamj), ((zB, zB), ![0, 0])) = 0 := by
    rw [lseDistKKTMap_def]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp
    · simp
    · ext i; fin_cases i <;> simp
  have hAct : egoLseConstraint FE ε zB lamE = 0 ∨ unsafeLseConstraint Fj ε zB lamj = 0 := by
    by_contra hBoth
    push Not at hBoth
    have hE_lt : egoLseConstraint FE ε zB lamE < 0 :=
      lt_of_le_of_ne (egoLseConstraint_nonpos_iff.mpr hzB_mem.1) hBoth.1
    have hj_lt : unsafeLseConstraint Fj ε zB lamj < 0 :=
      lt_of_le_of_ne (unsafeLseConstraint_nonpos_iff.mpr hzB_mem.2) hBoth.2
    have hcontE : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ egoLseConstraint FE ε z lamE) :=
      continuous_iff_continuousAt.mpr fun z ↦
        (differentiableAt_egoLseConstraint ε lamE hStdE z).continuousAt
    have hcontj : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦
        unsafeLseConstraint Fj ε z lamj) := by
      have hEq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ unsafeLseConstraint Fj ε z lamj) =
          fun z ↦ egoLseConstraint Fj ε z lamj := by
        ext z; exact unsafeLseConstraint_eq_egoLseConstraint Fj ε z lamj
      rw [hEq]
      exact continuous_iff_continuousAt.mpr fun z ↦
        (differentiableAt_egoLseConstraint ε lamj hStdj z).continuousAt
    let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have hray_cont : Continuous (fun t : ℝ ↦ zB + t • e1) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hopen : IsOpen ((fun t : ℝ ↦ zB + t • e1) ⁻¹'
        ({z | egoLseConstraint FE ε z lamE < 0} ∩ {z | unsafeLseConstraint Fj ε z lamj < 0})) :=
      ((isOpen_Iio.preimage hcontE).inter (isOpen_Iio.preimage hcontj)).preimage hray_cont
    obtain ⟨δ, hδ_pos, hball⟩ :=
      Metric.mem_nhds_iff.mp (hopen.mem_nhds (x := (0 : ℝ)) (by simpa using And.intro hE_lt hj_lt))
    have hmem_half : zB + (δ / 2) • e1 ∈ K := by
      have hdist : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos
      rcases hball hdist with ⟨h1, h2⟩
      exact ⟨egoLseConstraint_nonpos_iff.mp h1.le, unsafeLseConstraint_nonpos_iff.mp h2.le⟩
    have hle := hzB_max hmem_half
    change (zB + (δ / 2) • e1).ofLp 0 ≤ zB.ofLp 0 at hle
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1, mul_one] at hle
    linarith
  refine ⟨FE, Fj, lamE, lamj, ε, zB, hε, hStdE, hStdj, hRankE, hRankj, hDisjOrig, hOptB,
    hZero0, fun mu hmu hSC ↦ ?_⟩
  rcases hAct with hActE | hActj
  · have hStat1 : mu 0 • gradient (fun z ↦ egoLseConstraint FE ε z lamE) zB = 0 := by
      have h1 := congr_arg (fun p ↦ p.1.1) hmu
      simpa [lseDistKKTMap_def] using h1
    obtain ⟨xE0, hxE0⟩ := exists_lseEpsPlus_lt_log_succ_div_eps_of_standard
      Nat.zero_lt_one hε lamE hStdE (fun x ↦ hRankE x lamE)
    have hgradE_ne : gradient (fun z ↦ egoLseConstraint FE ε z lamE) zB ≠ 0 := by
      intro h0
      have hfd0 : fderiv ℝ (fun z ↦ egoLseConstraint FE ε z lamE) zB = 0 := by
        have := congr_arg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))) h0
        simpa [gradient] using this
      have hineq := fderiv_apply_sub_le_sub_of_convexOn (y := xE0)
        (convexOn_egoLseConstraint hε (fun i ↦ hStdE.convex_fun i lamE))
        (differentiableAt_egoLseConstraint ε lamE hStdE zB)
      rw [hfd0, zero_apply, hActE, sub_zero, egoLseConstraint_def] at hineq
      linarith
    have hmu0 : mu 0 = 0 := (smul_eq_zero.mp hStat1).resolve_right hgradE_ne
    exact holdsStrictComplementarity_iff.mp hSC 0 ⟨hmu0, by simpa using hActE⟩
  · have hStat2 : mu 1 • gradient (fun z ↦ unsafeLseConstraint Fj ε z lamj) zB = 0 := by
      have h2 := congr_arg (fun p ↦ p.1.2) hmu
      simpa [lseDistKKTMap_def] using h2
    obtain ⟨xj0, hxj0⟩ := exists_lseEpsPlus_lt_log_succ_div_eps_of_standard
      Nat.zero_lt_one hε lamj hStdj (fun x ↦ hRankj x lamj)
    have hgradj_ne : gradient (fun z ↦ unsafeLseConstraint Fj ε z lamj) zB ≠ 0 := by
      intro h0
      have hfd0 : fderiv ℝ (fun z ↦ unsafeLseConstraint Fj ε z lamj) zB = 0 := by
        have := congr_arg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))) h0
        simpa [gradient] using this
      have hdiffj : DifferentiableAt ℝ (fun z ↦ unsafeLseConstraint Fj ε z lamj) zB := by
        have hEq : (fun z ↦ unsafeLseConstraint Fj ε z lamj) =
            fun z ↦ egoLseConstraint Fj ε z lamj := by
          ext z; exact unsafeLseConstraint_eq_egoLseConstraint Fj ε z lamj
        rw [hEq]; exact differentiableAt_egoLseConstraint ε lamj hStdj zB
      have hineq := fderiv_apply_sub_le_sub_of_convexOn (y := xj0)
        (convexOn_unsafeLseConstraint hε (fun k ↦ hStdj.convex_fun k lamj)) hdiffj
      rw [hfd0, zero_apply, hActj, sub_zero, unsafeLseConstraint_def] at hineq
      linarith
    have hmu1 : mu 1 = 0 := (smul_eq_zero.mp hStat2).resolve_right hgradj_ne
    exact holdsStrictComplementarity_iff.mp hSC 1 ⟨hmu1, by simpa using hActj⟩

/-! ## 4. Block Saddle-Point Matrix Inversion (`root.tex:365-412`) -/

/-- Quadratic form identity for `distDiffHessianBlock N` (`root.tex:369`, `399`). -/
theorem dotProduct_distDiffHessianBlock_mulVec {N : ℕ} (x : Fin N ⊕ Fin N → ℝ) :
    x ⬝ᵥ (distDiffHessianBlock N *ᵥ x) =
      ∑ i : Fin N, (x (Sum.inl i) - x (Sum.inr i)) ^ 2 := by
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := (Sum.elim_comp_inl_inr x).symm
  conv_lhs => rw [hx, distDiffHessianBlock_mulVec_sumElim]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    Pi.sub_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The objective Hessian block $\begin{bmatrix} I & -I \\ -I & I \end{bmatrix}$ is positive
semidefinite (`root.tex:399`). -/
theorem posSemidef_distDiffHessianBlock (N : ℕ) : (distDiffHessianBlock N).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [distDiffHessianBlock_def]
    refine Matrix.IsHermitian.fromBlocks Matrix.isHermitian_one ?_ Matrix.isHermitian_one
    rw [conjTranspose_neg, conjTranspose_one]
  · simp only [star_trivial, dotProduct_distDiffHessianBlock_mulVec]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

private theorem dotProduct_fromBlocks_smul_mulVec {N : ℕ}
    (HE Hj : Matrix (Fin N) (Fin N) ℝ) (mu1 mu2 : ℝ) (x : Fin N ⊕ Fin N → ℝ) :
    x ⬝ᵥ (Matrix.fromBlocks (mu1 • HE) 0 0 (mu2 • Hj) *ᵥ x) =
      mu1 * ((x ∘ Sum.inl) ⬝ᵥ (HE *ᵥ (x ∘ Sum.inl))) +
        mu2 * ((x ∘ Sum.inr) ⬝ᵥ (Hj *ᵥ (x ∘ Sum.inr))) := by
  have hmul : Matrix.fromBlocks (mu1 • HE) 0 0 (mu2 • Hj) *ᵥ x =
      Sum.elim ((mu1 • HE) *ᵥ (x ∘ Sum.inl)) ((mu2 • Hj) *ᵥ (x ∘ Sum.inr)) := by
    conv_lhs => rw [← Sum.elim_comp_inl_inr x]
    simp [Matrix.fromBlocks_mulVec]
  rw [hmul]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Function.comp_apply]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- If $H_E$ and $H_j$ are positive definite and $\mu_1, \mu_2 > 0$, then the block-diagonal
matrix $\begin{bmatrix} \mu_1 H_E & 0 \\ 0 & \mu_2 H_j \end{bmatrix}$ is positive definite
(`root.tex:399`). -/
theorem posDef_fromBlocks_smul {N : ℕ} {HE Hj : Matrix (Fin N) (Fin N) ℝ} {mu1 mu2 : ℝ}
    (hHE : HE.PosDef) (hHj : Hj.PosDef) (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) :
    (Matrix.fromBlocks (mu1 • HE) 0 0 (mu2 • Hj)).PosDef := by
  have h1 : (mu1 • HE).IsHermitian := hHE.isHermitian.smul (IsSelfAdjoint.all mu1)
  have h2 : (mu2 • Hj).IsHermitian := hHj.isHermitian.smul (IsSelfAdjoint.all mu2)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.IsHermitian.fromBlocks h1 Matrix.conjTranspose_zero h2) fun x hx ↦ ?_
  simp only [star_trivial, dotProduct_fromBlocks_smul_mulVec]
  have hsplit : x ∘ Sum.inl ≠ 0 ∨ x ∘ Sum.inr ≠ 0 := by
    by_contra! h
    apply hx
    rw [← Sum.elim_comp_inl_inr x, h.1, h.2]
    ext (i | i) <;> rfl
  rcases hsplit with hinl | hinr
  · have hpos1 : 0 < (x ∘ Sum.inl) ⬝ᵥ (HE *ᵥ (x ∘ Sum.inl)) := by
      simpa using hHE.dotProduct_mulVec_pos hinl
    have hnonneg2 : 0 ≤ (x ∘ Sum.inr) ⬝ᵥ (Hj *ᵥ (x ∘ Sum.inr)) := by
      simpa using hHj.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    exact add_pos_of_pos_of_nonneg (mul_pos hmu1 hpos1) (mul_nonneg hmu2.le hnonneg2)
  · have hnonneg1 : 0 ≤ (x ∘ Sum.inl) ⬝ᵥ (HE *ᵥ (x ∘ Sum.inl)) := by
      simpa using hHE.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have hpos2 : 0 < (x ∘ Sum.inr) ⬝ᵥ (Hj *ᵥ (x ∘ Sum.inr)) := by
      simpa using hHj.dotProduct_mulVec_pos hinr
    exact add_pos_of_nonneg_of_pos (mul_nonneg hmu1.le hnonneg1) (mul_pos hmu2 hpos2)

/-- The Lagrangian Hessian matrix $A = \begin{bmatrix} I & -I \\ -I & I \end{bmatrix} +
\begin{bmatrix} \mu_1^* H_E & 0 \\ 0 & \mu_2^* H_j \end{bmatrix}$ (`\label{eq:Amatrix}`,
`root.tex:365-370`, `400`) is positive definite. -/
theorem posDef_lseDistKKTBlockA {N : ℕ} {HE Hj : Matrix (Fin N) (Fin N) ℝ} {mu1 mu2 : ℝ}
    (hHE : HE.PosDef) (hHj : Hj.PosDef) (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) :
    (lseDistKKTBlockA HE Hj mu1 mu2).PosDef := by
  rw [lseDistKKTBlockA_def]
  exact (posDef_fromBlocks_smul hHE hHj hmu1 hmu2).posSemidef_add
    (posSemidef_distDiffHessianBlock N)

/-- Because $A$ is positive definite, $A$ is nonsingular (`IsUnit`) (`root.tex:400`). -/
theorem isUnit_lseDistKKTBlockA {N : ℕ} {HE Hj : Matrix (Fin N) (Fin N) ℝ} {mu1 mu2 : ℝ}
    (hHE : HE.PosDef) (hHj : Hj.PosDef) (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) :
    IsUnit (lseDistKKTBlockA HE Hj mu1 mu2) :=
  (posDef_lseDistKKTBlockA hHE hHj hmu1 hmu2).isUnit

/-- When both constraint gradient vectors are nonzero, $B^\intercal$ has injective `mulVec`
action (`\label{eq:Bmatrix}`, `root.tex:375-376`, `403`). -/
theorem mulVec_injective_transpose_lseDistKKTBlockB {N : ℕ} {gE gj : Fin N → ℝ}
    (hgE : gE ≠ 0) (hgj : gj ≠ 0) : Function.Injective (lseDistKKTBlockB gE gj)ᵀ.mulVec := by
  intro y₁ y₂ hy
  have hsub : (lseDistKKTBlockB gE gj)ᵀ *ᵥ (y₁ - y₂) = 0 := by
    rw [Matrix.mulVec_sub, hy, sub_self]
  obtain ⟨kE, hkE⟩ : ∃ k : Fin N, gE k ≠ 0 := Function.ne_iff.mp hgE
  obtain ⟨kj, hkj⟩ : ∃ k : Fin N, gj k ≠ 0 := Function.ne_iff.mp hgj
  have hy0 : (y₁ - y₂) 0 = 0 := by
    have hE := congr_fun hsub (Sum.inl kE)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      lseDistKKTBlockB_zero_inl, lseDistKKTBlockB_one_inl, zero_mul, add_zero,
      Pi.zero_apply] at hE
    exact (mul_eq_zero.mp hE).resolve_left hkE
  have hy1 : (y₁ - y₂) 1 = 0 := by
    have hj := congr_fun hsub (Sum.inr kj)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      lseDistKKTBlockB_zero_inr, lseDistKKTBlockB_one_inr, zero_mul, zero_add,
      Pi.zero_apply] at hj
    exact (mul_eq_zero.mp hj).resolve_left hkj
  apply sub_eq_zero.mp
  ext i; fin_cases i
  · exact hy0
  · exact hy1

/-- When both constraint gradient vectors are nonzero, $B$ has full row rank (`root.tex:403`). -/
theorem hasFullRowRank_lseDistKKTBlockB {N : ℕ} {gE gj : Fin N → ℝ}
    (hgE : gE ≠ 0) (hgj : gj ≠ 0) :
    HasFullRowRank ((lseDistKKTBlockB gE gj).submatrix id finSumFinEquiv.symm) := by
  rw [hasFullRowRank_iff]
  intro y hy
  apply mulVec_injective_transpose_lseDistKKTBlockB hgE hgj
  rw [Matrix.mulVec_zero]
  ext k
  simpa [Matrix.mulVec, dotProduct] using congr_fun hy (finSumFinEquiv k)

/-- If $A$ is positive definite and $B$ has full row rank, then $B A^{-1} B^\intercal$ is
positive definite (`root.tex:405`). -/
theorem posDef_mul_inv_mul_transpose {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin m) (Fin d) ℝ}
    (hA : A.PosDef) (hB : HasFullRowRank B) : (B * A⁻¹ * Bᵀ).PosDef := by
  have hB' : Function.Injective Bᵀ.mulVec := by
    rwa [← hasFullColumnRank_def, ← hasFullRowRank_def]
  have hConj : ((Bᵀ)ᴴ * A⁻¹ * Bᵀ).PosDef := hA.inv.conjTranspose_mul_mul_same hB'
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using hConj

/-- If $\mu_1, \mu_2 > 0$, then $\mathrm{diag}(\mu_1, \mu_2)$ is positive definite
(`root.tex:406`). -/
theorem posDef_diagonal_mu {mu1 mu2 : ℝ} (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) :
    (Matrix.diagonal ![mu1, mu2]).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_diagonal _) fun x hx ↦ ?_
  have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h
    apply hx; ext i; fin_cases i
    · exact h.1
    · exact h.2
  simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases hx01 with h0 | h1
  · have hpos : 0 < mu1 * (x 0 ^ 2) := mul_pos hmu1 (sq_pos_of_ne_zero h0)
    have hnn : 0 ≤ mu2 * (x 1 ^ 2) := mul_nonneg hmu2.le (sq_nonneg _)
    linarith
  · have hnn : 0 ≤ mu1 * (x 0 ^ 2) := mul_nonneg hmu1.le (sq_nonneg _)
    have hpos : 0 < mu2 * (x 1 ^ 2) := mul_pos hmu2 (sq_pos_of_ne_zero h1)
    linarith

/-- If $\mu_1, \mu_2 > 0$, $A$ is PD, and $B$ has full row rank, then
$\mathrm{diag}(\bm \mu^*) B A^{-1} B^\intercal$ is invertible (`root.tex:406-409`). -/
theorem isUnit_diagonal_mu_mul_schur {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin 2) (Fin d) ℝ} {mu1 mu2 : ℝ}
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hA : A.PosDef) (hB : HasFullRowRank B) :
    IsUnit (Matrix.diagonal ![mu1, mu2] * (B * A⁻¹ * Bᵀ)) :=
  (posDef_diagonal_mu hmu1 hmu2).isUnit.mul (posDef_mul_inv_mul_transpose hA hB).isUnit

/-- The closed-form inverse block matrix for $\begin{bmatrix} A & B^\intercal \\ C & 0
\end{bmatrix}$ from [Prop. 3.9.7]{bernstein2018scalar} (`root.tex:389-395`). -/
noncomputable def blockSaddlePointInv {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B C : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ :=
  let S := C * A⁻¹ * Bᵀ
  Matrix.fromBlocks (A⁻¹ - A⁻¹ * Bᵀ * S⁻¹ * C * A⁻¹) (A⁻¹ * Bᵀ * S⁻¹) (S⁻¹ * C * A⁻¹) (-S⁻¹)

theorem blockSaddlePointInv_def {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B C : Matrix (Fin m) (Fin d) ℝ) :
    blockSaddlePointInv A B C =
      Matrix.fromBlocks
        (A⁻¹ - A⁻¹ * Bᵀ * (C * A⁻¹ * Bᵀ)⁻¹ * C * A⁻¹) (A⁻¹ * Bᵀ * (C * A⁻¹ * Bᵀ)⁻¹)
        ((C * A⁻¹ * Bᵀ)⁻¹ * C * A⁻¹) (-(C * A⁻¹ * Bᵀ)⁻¹) := by rfl

/-- Verification of [Prop. 3.9.7]{bernstein2018scalar} (`root.tex:389-395`). -/
theorem blockSaddlePoint_mul_invFormula {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B C : Matrix (Fin m) (Fin d) ℝ)
    (hA : IsUnit A) (hS : IsUnit (C * A⁻¹ * Bᵀ)) :
    Matrix.fromBlocks A Bᵀ C 0 * blockSaddlePointInv A B C = 1 := by
  set S := C * A⁻¹ * Bᵀ
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_isUnit_det A |>.mp hA)
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_isUnit_det S |>.mp hS)
  rw [blockSaddlePointInv_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, add_zero]
  have h11 : A * (A⁻¹ - A⁻¹ * Bᵀ * S⁻¹ * C * A⁻¹) + Bᵀ * (S⁻¹ * C * A⁻¹) = 1 := by
    calc
      A * (A⁻¹ - A⁻¹ * Bᵀ * S⁻¹ * C * A⁻¹) + Bᵀ * (S⁻¹ * C * A⁻¹)
        = A * A⁻¹ - (A * A⁻¹) * Bᵀ * S⁻¹ * C * A⁻¹ + Bᵀ * S⁻¹ * C * A⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.mul_assoc]
      _ = 1 := by rw [hAA, Matrix.one_mul, sub_add_cancel]
  have h12 : A * (A⁻¹ * Bᵀ * S⁻¹) + Bᵀ * (-S⁻¹) = 0 := by
    calc
      A * (A⁻¹ * Bᵀ * S⁻¹) + Bᵀ * (-S⁻¹)
        = (A * A⁻¹) * Bᵀ * S⁻¹ - Bᵀ * S⁻¹ := by
          simp only [Matrix.mul_neg, ← sub_eq_add_neg, Matrix.mul_assoc]
      _ = 0 := by rw [hAA, Matrix.one_mul, sub_self]
  have h21 : C * (A⁻¹ - A⁻¹ * Bᵀ * S⁻¹ * C * A⁻¹) = 0 := by
    calc
      C * (A⁻¹ - A⁻¹ * Bᵀ * S⁻¹ * C * A⁻¹)
        = C * A⁻¹ - ((C * A⁻¹ * Bᵀ) * S⁻¹) * C * A⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.mul_assoc]
      _ = 0 := by
          change C * A⁻¹ - (S * S⁻¹) * C * A⁻¹ = 0
          rw [hSS, Matrix.one_mul, sub_self]
  have h22 : C * (A⁻¹ * Bᵀ * S⁻¹) = 1 := by
    calc
      C * (A⁻¹ * Bᵀ * S⁻¹) = (C * A⁻¹ * Bᵀ) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := hSS
  rw [h11, h12, h21, h22, Matrix.fromBlocks_one]

/-- When all constraints are active ($D = 0$), `kktJacobianNu A B mu 0` is invertible whenever
$A$ and $\mathrm{diag}(\bm \mu^*) B A^{-1} B^\intercal$ are invertible (`root.tex:396`). -/
theorem isUnit_kktJacobianNu_of_active {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin m) (Fin d) ℝ} {mu : Fin m → ℝ}
    (hA : IsUnit A) (hS : IsUnit (Matrix.diagonal mu * (B * A⁻¹ * Bᵀ))) :
    IsUnit (kktJacobianNu A B mu 0) := by
  have hdiag0 : Matrix.diagonal (0 : Fin m → ℝ) = 0 := Matrix.diagonal_zero
  have hS' : IsUnit ((Matrix.diagonal mu * B) * A⁻¹ * Bᵀ) := by
    simpa only [Matrix.mul_assoc] using hS
  have hmul : kktJacobianNu A B mu 0 * blockSaddlePointInv A B (Matrix.diagonal mu * B) = 1 := by
    rw [kktJacobianNu_def, hdiag0]
    exact blockSaddlePoint_mul_invFormula A B (Matrix.diagonal mu * B) hA hS'
  have hdet :
      (kktJacobianNu A B mu 0).det * (blockSaddlePointInv A B (Matrix.diagonal mu * B)).det = 1 :=
    by rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_exists_inv.mpr ⟨_, hdet⟩)

/-- Matrix form of **Theorem 2** (`\label{thm:jacobian_inverse}`, `root.tex:356-412`). -/
theorem isUnit_kktJacobianNu_lseDist {N : ℕ}
    {HE Hj : Matrix (Fin N) (Fin N) ℝ} {gE gj : Fin N → ℝ} {mu1 mu2 : ℝ}
    (hHE : HE.PosDef) (hHj : Hj.PosDef) (hmu1 : 0 < mu1) (hmu2 : 0 < mu2)
    (hgE : gE ≠ 0) (hgj : gj ≠ 0) :
    IsUnit
      (kktJacobianNu
        ((lseDistKKTBlockA HE Hj mu1 mu2).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
        ((lseDistKKTBlockB gE gj).submatrix id finSumFinEquiv.symm) ![mu1, mu2] 0) := by
  have hA_posDef :
      ((lseDistKKTBlockA HE Hj mu1 mu2).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm).PosDef :=
    (posDef_lseDistKKTBlockA hHE hHj hmu1 hmu2).submatrix finSumFinEquiv.symm.injective
  have hB_rank : HasFullRowRank ((lseDistKKTBlockB gE gj).submatrix id finSumFinEquiv.symm) :=
    hasFullRowRank_lseDistKKTBlockB hgE hgj
  exact isUnit_kktJacobianNu_of_active hA_posDef.isUnit
    (isUnit_diagonal_mu_mul_schur hmu1 hmu2 hA_posDef hB_rank)

end Papers.arxiv_2503_12003
