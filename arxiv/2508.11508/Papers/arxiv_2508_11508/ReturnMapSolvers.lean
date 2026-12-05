module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Nevland, Inga Berre, Jakub Wiktor
   Both, Eirik Keilegavlen, "Augmented Lagrangian Solvers for Poroelasticity with Fracture
   Contact Mechanics", arXiv:2508.11508, https://arxiv.org/abs/2508.11508. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ConvergenceRate
public import PaperLib.Topology.Hyperspace.CompactLimits
public import Papers.arxiv_2508_11508.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2508_11508.ComplementarityGNM

/-!
# Implicit Return Map Method, Uzawa Convergence, and Return-Map Stabilized Generalized Newton

Formalization under standard Lean axioms of Sections 3.2–3.3 and the analytical mechanisms of
Sections 4.2–4.3 of Nevland, Berre, Both, and Keilegavlen (`arXiv:2508.11508`): Hilbert metric
projection geometry of the Simo–Laursen return maps, equivalence of IRM with regularized
complementarity, implicit Uzawa exactness and compliant Q-linear rate $K_n / (K_n + c)$, asymptotic
$c \to \infty$ analysis (unscaled lag counterexamples, $1/c$-rescaled convergence, and
Painlevé–Kuratowski zero-set convergence), and GNM-RM cone feasibility, local Q-quadratic /
Q-superlinear convergence preservation, kink equality, and two-step anti-cycling stabilization.

## Main declarations

- Projection & IRM: `eq_normalReturnMap_iff_variational`, `eq_tangentialReturnMap_iff_variational`,
  `lipschitzWith_contactReturnMap`, `isIRMStep_iff_regularizedSystemResidual_eq_zero`,
  `existsUnique_regComplFun_eq_zero`.
- Uzawa & asymptotic $c \to \infty$: `contactReturnMap_trial_fixedPoint_iff`,
  `irm_tendsto_exact_contact_and_residual`, `convergesQLinearlyTo_uzawaCompliantIter`,
  `not_tendsto_regNormalComplFun_sub_normalComplFun_atTop`,
  `tendsto_one_div_mul_regNormalComplFun_sub_atTop`,
  `tendsto_one_div_smul_regTangentialComplFun_sub_atTop`, `seqSetLiminf_regContactZeroSet_eq`,
  `seqSetLimsup_regContactZeroSet_eq`.
- GNM-RM & anti-cycling: `IsGNMRMStep.cone_feasible_of_not_converged`,
  `IsGNMRMStep.of_feasible_root`, `convergesQSuperlinearlyTo_of_gnmrm_quadratic_trial`,
  `norm_contactReturnMap_snd_add_smul_eq_frictionBound`, `antiCyclingResidual`,
  `antiCyclingResidual_eq_zero_iff`, `antiCycling_gnm_two_cycle`, `antiCycling_gnmrm_two_step_root`.

## Source correspondence

- `Manuscript_Revised.tex`: Section 3.2, Section 3.3, Sections 4.2–4.3.

## Formalization Notes

- Section 3.2 (`Manuscript_Revised.tex`, line 429, `arXiv:2508.11508`) states that as
  $c \to \infty$, the regularized complementarity functions converge to the exact complementarity
  functions. At fixed $\lambda \ne \lambda^{(k)}$, the unscaled difference retains an $O(1)$ lag at
  closed stick; rescaling by $1/c$ restores uniform $O(1/c)$ convergence and Painlevé–Kuratowski
  (`seqSetLiminf` / `seqSetLimsup`) convergence of the regularized contact zero sets to
  `exactContactZeroSet`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2508_11508
open Filter InnerProductSpace Set Topology
open scoped InnerProductSpace NNReal Topology

/-! ### 1. Hilbert Metric Projection Geometry of the Simo–Laursen Return Maps -/
section ReturnMapGeometry
/-- Variational inequality characterization of `normalReturnMap` onto $(-\infty, 0]$. -/
theorem eq_normalReturnMap_iff_variational (x y : ℝ) :
    y = normalReturnMap x ↔ y ≤ 0 ∧ ∀ z ≤ 0, (x - y) * (z - y) ≤ 0 := by
  refine ⟨?_, fun ⟨hy, hvi⟩ ↦ ?_⟩
  · rintro rfl; refine ⟨normalReturnMap_nonpos x, fun z hz ↦ ?_⟩
    rcases le_or_gt x 0 with hx | hx
    · rw [normalReturnMap_of_nonpos hx]; ring_nf; linarith
    · rw [normalReturnMap_of_pos hx]; nlinarith
  · have h1 := hvi (normalReturnMap x) (normalReturnMap_nonpos x)
    have h2 : (x - normalReturnMap x) * (y - normalReturnMap x) ≤ 0 := by
      rcases le_or_gt x 0 with hx | hx
      · rw [normalReturnMap_of_nonpos hx]; ring_nf; linarith
      · rw [normalReturnMap_of_pos hx]; nlinarith
    nlinarith [sq_nonneg (y - normalReturnMap x)]
/-- Nearest-point optimality of `normalReturnMap x` over $(-\infty, 0]$. -/
theorem abs_sub_normalReturnMap_le (x : ℝ) {z : ℝ} (hz : z ≤ 0) :
    |x - normalReturnMap x| ≤ |x - z| := by
  have hvi := (eq_normalReturnMap_iff_variational x (normalReturnMap x)).mp rfl |>.2 z hz
  have hsq : |x - normalReturnMap x| ^ 2 ≤ |x - z| ^ 2 := by
    rw [sq_abs, sq_abs]
    have hid : (x - z) ^ 2 - (x - normalReturnMap x) ^ 2 =
        (normalReturnMap x - z) ^ 2 - 2 * ((x - normalReturnMap x) * (z - normalReturnMap x)) := by
      ring
    nlinarith [sq_nonneg (normalReturnMap x - z)]
  exact (abs_le_of_sq_le_sq' hsq (abs_nonneg _)).2
/-- Firm nonexpansiveness of `normalReturnMap` on $\mathbb{R}$. -/
theorem normalReturnMap_firmlyNonexpansive (x₁ x₂ : ℝ) :
    (normalReturnMap x₁ - normalReturnMap x₂) ^ 2 ≤
      (normalReturnMap x₁ - normalReturnMap x₂) * (x₁ - x₂) := by
  have h1 := (eq_normalReturnMap_iff_variational x₁ (normalReturnMap x₁)).mp rfl |>.2
    (normalReturnMap x₂) (normalReturnMap_nonpos x₂)
  have h2 := (eq_normalReturnMap_iff_variational x₂ (normalReturnMap x₂)).mp rfl |>.2
    (normalReturnMap x₁) (normalReturnMap_nonpos x₁)
  nlinarith

/-- Nonexpansiveness bound $|P(x_1) - P(x_2)| \le |x_1 - x_2|$ for `normalReturnMap`. -/
theorem abs_normalReturnMap_sub_le (x₁ x₂ : ℝ) :
    |normalReturnMap x₁ - normalReturnMap x₂| ≤ |x₁ - x₂| := by
  have hle : |normalReturnMap x₁ - normalReturnMap x₂| ^ 2 ≤
      |normalReturnMap x₁ - normalReturnMap x₂| * |x₁ - x₂| := by
    rw [sq_abs]
    exact (normalReturnMap_firmlyNonexpansive x₁ x₂).trans ((le_abs_self _).trans_eq (abs_mul _ _))
  by_cases h0 : |normalReturnMap x₁ - normalReturnMap x₂| = 0
  · rw [h0]; exact abs_nonneg _
  · nlinarith [lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)]

/-- `normalReturnMap` is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_normalReturnMap : LipschitzWith 1 normalReturnMap :=
  LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    simpa [Real.dist_eq] using abs_normalReturnMap_sub_le x₁ x₂

section HilbertTangential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma tangentialReturnMap_variational_forward {b : ℝ} (hb : 0 ≤ b) (v z : E)
    (hz : ‖z‖ ≤ b) : ⟪v - tangentialReturnMap b v, z - tangentialReturnMap b v⟫_ℝ ≤ 0 := by
  rcases le_or_gt ‖v‖ b with hv | hv
  · rw [tangentialReturnMap_of_norm_le hv, sub_self, inner_zero_left]
  · rw [tangentialReturnMap_of_lt_norm hv]
    have hv_pos : 0 < ‖v‖ := lt_of_le_of_lt hb hv
    have hcoeff : 0 ≤ 1 - b / ‖v‖ := sub_nonneg.mpr ((div_le_one hv_pos).mpr hv.le)
    have hdiff : v - (b / ‖v‖) • v = (1 - b / ‖v‖) • v := by rw [sub_smul, one_smul]
    rw [hdiff, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hcs : ⟪v, z⟫_ℝ ≤ ‖v‖ * b :=
      (real_inner_le_norm v z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg v))
    have hprod : b / ‖v‖ * ‖v‖ ^ 2 = ‖v‖ * b := by
      rw [sq, ← mul_assoc, div_mul_cancel₀ b hv_pos.ne', mul_comm]
    exact mul_nonpos_of_nonneg_of_nonpos hcoeff (by linarith)

/-- Variational inequality characterization of `tangentialReturnMap b` ($b \ge 0$) onto the closed
ball of radius $b$. -/
theorem eq_tangentialReturnMap_iff_variational {b : ℝ} (hb : 0 ≤ b) (v w : E) :
    w = tangentialReturnMap b v ↔ ‖w‖ ≤ b ∧ ∀ z : E, ‖z‖ ≤ b → ⟪v - w, z - w⟫_ℝ ≤ 0 := by
  refine ⟨?_, fun ⟨hw, hvi⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨norm_tangentialReturnMap_le hb v, tangentialReturnMap_variational_forward hb v⟩
  · set p := tangentialReturnMap b v
    have h1 := hvi p (norm_tangentialReturnMap_le hb v)
    have h2 := tangentialReturnMap_variational_forward hb v w hw
    have hsum : ⟪v - w, p - w⟫_ℝ + ⟪v - p, w - p⟫_ℝ = ‖w - p‖ ^ 2 := by
      have hvw : v - w = (v - p) + (p - w) := by abel
      have hpw : p - w = -(w - p) := by abel
      rw [hvw, inner_add_left, hpw, inner_neg_right, inner_neg_left, inner_neg_right,
        neg_neg, real_inner_self_eq_norm_sq]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖w - p‖, norm_nonneg (w - p)]))

/-- Nearest-point optimality of `tangentialReturnMap b v` ($b \ge 0$) over the closed ball. -/
theorem norm_sub_tangentialReturnMap_le {b : ℝ} (hb : 0 ≤ b) (v : E) {z : E} (hz : ‖z‖ ≤ b) :
    ‖v - tangentialReturnMap b v‖ ≤ ‖v - z‖ := by
  set p := tangentialReturnMap b v
  have hvi := tangentialReturnMap_variational_forward hb v z hz
  have hdecomp : v - z = (v - p) + (p - z) := by abel
  have hsq : ‖v - p‖ ^ 2 ≤ ‖v - z‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real]
    have hip : ⟪v - p, p - z⟫_ℝ = -⟪v - p, z - p⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    nlinarith [sq_nonneg ‖p - z‖]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg (v - z))).2

/-- Strict uniqueness of the nearest-point minimizer `tangentialReturnMap b v` ($b \ge 0$). -/
theorem eq_tangentialReturnMap_of_norm_sub_le {b : ℝ} (hb : 0 ≤ b) {v z : E} (hz : ‖z‖ ≤ b)
    (hle : ‖v - z‖ ≤ ‖v - tangentialReturnMap b v‖) : z = tangentialReturnMap b v := by
  set p := tangentialReturnMap b v
  have hvi := tangentialReturnMap_variational_forward hb v z hz
  have hdecomp : v - z = (v - p) + (p - z) := by abel
  have hsq_le : ‖v - z‖ ^ 2 ≤ ‖v - p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [hdecomp, norm_add_sq_real] at hsq_le
  have hip : ⟪v - p, p - z⟫_ℝ = -⟪v - p, z - p⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  exact (sub_eq_zero.mp (norm_eq_zero.mp
    (by nlinarith [sq_nonneg ‖p - z‖, norm_nonneg (p - z)]))).symm

/-- Firm nonexpansiveness of `tangentialReturnMap b` ($b \ge 0$) on a real Hilbert space. -/
theorem tangentialReturnMap_firmlyNonexpansive {b : ℝ} (hb : 0 ≤ b) (u v : E) :
    ‖tangentialReturnMap b u - tangentialReturnMap b v‖ ^ 2 ≤
      ⟪tangentialReturnMap b u - tangentialReturnMap b v, u - v⟫_ℝ := by
  set pu := tangentialReturnMap b u; set pv := tangentialReturnMap b v
  have h1 := tangentialReturnMap_variational_forward hb u pv (norm_tangentialReturnMap_le hb v)
  have h2 := tangentialReturnMap_variational_forward hb v pu (norm_tangentialReturnMap_le hb u)
  have hid : ⟪u - pu, pv - pu⟫_ℝ + ⟪v - pv, pu - pv⟫_ℝ =
      ‖pu - pv‖ ^ 2 - ⟪pu - pv, u - v⟫_ℝ := by
    have huv : (v - pv) - (u - pu) = (pu - pv) - (u - v) := by abel
    have hneg : pv - pu = -(pu - pv) := by abel
    rw [hneg, inner_neg_right, add_comm, ← sub_eq_add_neg, ← inner_sub_left, huv,
      inner_sub_left, real_inner_comm (u - v) (pu - pv), real_inner_self_eq_norm_sq]
  linarith

/-- Metric nonexpansiveness of `tangentialReturnMap b` ($b \ge 0$) on a real Hilbert space. -/
theorem norm_tangentialReturnMap_sub_le {b : ℝ} (hb : 0 ≤ b) (u v : E) :
    ‖tangentialReturnMap b u - tangentialReturnMap b v‖ ≤ ‖u - v‖ := by
  set d := tangentialReturnMap b u - tangentialReturnMap b v
  have hle : ‖d‖ ^ 2 ≤ ‖d‖ * ‖u - v‖ :=
    (tangentialReturnMap_firmlyNonexpansive hb u v).trans (real_inner_le_norm d (u - v))
  by_cases hd : ‖d‖ = 0
  · rw [hd]; exact norm_nonneg _
  · nlinarith [lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)]

/-- `tangentialReturnMap b` ($b \ge 0$) is $1$-Lipschitz on any real inner product space. -/
theorem lipschitzWith_tangentialReturnMap {b : ℝ} (hb : 0 ≤ b) :
    LipschitzWith 1 (tangentialReturnMap b : E → E) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [dist_eq_norm] using norm_tangentialReturnMap_sub_le hb u v

/-- Radius-sensitivity bound $\|\Pi_{B(0, b_1)}(v) - \Pi_{B(0, b_2)}(v)\| \le |b_1 - b_2|$. -/
theorem norm_tangentialReturnMap_sub_of_bounds_le {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (v : F) : ‖tangentialReturnMap b₁ v - tangentialReturnMap b₂ v‖ ≤ |b₁ - b₂| := by
  have aux {a c : ℝ} (ha : 0 ≤ a) (hc : a ≤ c) :
      ‖tangentialReturnMap a v - tangentialReturnMap c v‖ ≤ c - a := by
    rcases le_or_gt ‖v‖ a with hva | hva
    · rw [tangentialReturnMap_of_norm_le hva, tangentialReturnMap_of_norm_le (hva.trans hc),
        sub_self, norm_zero]; linarith
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_lt ha hva
      rw [tangentialReturnMap_of_lt_norm hva]
      rcases le_or_gt ‖v‖ c with hvc | hvc
      · rw [tangentialReturnMap_of_norm_le hvc]
        have hdiff : (a / ‖v‖) • v - v = (a / ‖v‖ - 1) • v := by rw [sub_smul, one_smul]
        rw [hdiff, norm_smul, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr ((div_le_one hv_pos).mpr hva.le)),
          neg_sub, sub_mul, one_mul, div_mul_cancel₀ a hv_pos.ne']; linarith
      · rw [tangentialReturnMap_of_lt_norm hvc, ← sub_smul, norm_smul, Real.norm_eq_abs,
          ← sub_div, abs_div, abs_of_pos hv_pos, div_mul_cancel₀ _ hv_pos.ne',
          abs_of_nonpos (by linarith)]; linarith
  rcases le_total b₁ b₂ with hle | hle
  · rw [abs_of_nonpos (by linarith), neg_sub]; exact aux hb₁ hle
  · rw [norm_sub_rev, abs_of_nonneg (by linarith)]; exact aux hb₂ hle

end HilbertTangential

section ContactConeProjection

/-- Normal cone feasibility `(contactReturnMap μ p).1 ≤ 0`. -/
theorem contactReturnMap_fst_nonpos {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (μ : ℝ) (p : ℝ × E) : (contactReturnMap μ p).1 ≤ 0 := by
  rw [contactReturnMap_fst]; exact normalReturnMap_nonpos p.1

/-- Tangential Coulomb cone feasibility for `contactReturnMap μ` ($\mu \ge 0$). -/
theorem norm_contactReturnMap_snd_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ} (hμ : 0 ≤ μ) (p : ℝ × E) :
    ‖(contactReturnMap μ p).2‖ ≤ -μ * (contactReturnMap μ p).1 := by
  rw [contactReturnMap_snd, contactReturnMap_fst]
  simpa [frictionBound_def] using
    norm_tangentialReturnMap_le (frictionBound_nonneg hμ (normalReturnMap_nonpos p.1)) p.2

/-- Exact fixed-point characterization of `contactReturnMap μ` ($\mu \ge 0$) as the Coulomb cone. -/
theorem contactReturnMap_eq_self_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ} (hμ : 0 ≤ μ) (p : ℝ × E) :
    contactReturnMap μ p = p ↔ p.1 ≤ 0 ∧ ‖p.2‖ ≤ -μ * p.1 := by
  refine ⟨fun hp ↦ hp ▸ ⟨contactReturnMap_fst_nonpos μ p, norm_contactReturnMap_snd_le hμ p⟩,
    fun ⟨hp1, hp2⟩ ↦ Prod.ext (by rw [contactReturnMap_fst, normalReturnMap_of_nonpos hp1])
      (by rw [contactReturnMap_snd, normalReturnMap_of_nonpos hp1]
          exact tangentialReturnMap_of_norm_le (by rwa [frictionBound_def]))⟩

/-- Componentwise tangential perturbation bound for `contactReturnMap μ` ($\mu \ge 0$). -/
theorem norm_contactReturnMap_snd_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} (hμ : 0 ≤ μ) (p q : ℝ × E) :
    ‖(contactReturnMap μ p).2 - (contactReturnMap μ q).2‖ ≤ μ * |p.1 - q.1| + ‖p.2 - q.2‖ := by
  rw [contactReturnMap_snd, contactReturnMap_snd]
  set b₁ := frictionBound μ (normalReturnMap p.1); set b₂ := frictionBound μ (normalReturnMap q.1)
  have hb₁ : 0 ≤ b₁ := frictionBound_nonneg hμ (normalReturnMap_nonpos p.1)
  have hb₂ : 0 ≤ b₂ := frictionBound_nonneg hμ (normalReturnMap_nonpos q.1)
  have hrad : ‖tangentialReturnMap b₁ p.2 - tangentialReturnMap b₂ p.2‖ ≤ μ * |p.1 - q.1| := by
    refine (norm_tangentialReturnMap_sub_of_bounds_le hb₁ hb₂ p.2).trans ?_
    have hfb : b₁ - b₂ = -μ * (normalReturnMap p.1 - normalReturnMap q.1) := by
      simp only [b₁, b₂, frictionBound_def]; ring
    rw [hfb, abs_mul, abs_neg, abs_of_nonneg hμ]
    exact mul_le_mul_of_nonneg_left (abs_normalReturnMap_sub_le p.1 q.1) hμ
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hrad (norm_tangentialReturnMap_sub_le hb₂ p.2 q.2))

/-- Explicit $L^2$-product norm bound for `contactReturnMap μ` with constant $\sqrt{2 (1 + \mu^2)}$.
-/
theorem norm_contactReturnMap_sub_le_withLp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} (hμ : 0 ≤ μ) (p q : WithLp 2 (ℝ × E)) :
    ‖WithLp.toLp 2 (contactReturnMap μ (WithLp.ofLp p)) -
        WithLp.toLp 2 (contactReturnMap μ (WithLp.ofLp q))‖ ≤
      Real.sqrt (2 * (1 + μ ^ 2)) * ‖p - q‖ := by
  set p₀ := WithLp.ofLp p; set q₀ := WithLp.ofLp q
  have h1 : |(contactReturnMap μ p₀).1 - (contactReturnMap μ q₀).1| ≤ |p₀.1 - q₀.1| := by
    rw [contactReturnMap_fst, contactReturnMap_fst]; exact abs_normalReturnMap_sub_le p₀.1 q₀.1
  have h2 := norm_contactReturnMap_snd_sub_le hμ p₀ q₀
  have hlhs : ‖WithLp.toLp 2 (contactReturnMap μ p₀) -
      WithLp.toLp 2 (contactReturnMap μ q₀)‖ ^ 2 =
      |(contactReturnMap μ p₀).1 - (contactReturnMap μ q₀).1| ^ 2 +
        ‖(contactReturnMap μ p₀).2 - (contactReturnMap μ q₀).2‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
  have hrhs : ‖p - q‖ ^ 2 = |p₀.1 - q₀.1| ^ 2 + ‖p₀.2 - q₀.2‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [p₀, q₀, Real.norm_eq_abs]
  have hsq : ‖WithLp.toLp 2 (contactReturnMap μ p₀) -
      WithLp.toLp 2 (contactReturnMap μ q₀)‖ ^ 2 ≤
      (Real.sqrt (2 * (1 + μ ^ 2)) * ‖p - q‖) ^ 2 := by
    rw [hlhs, mul_pow, Real.sq_sqrt (by positivity), hrhs]
    have h1sq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h2sq := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (μ * |p₀.1 - q₀.1| - ‖p₀.2 - q₀.2‖), sq_nonneg |p₀.1 - q₀.1|,
      sq_nonneg (μ * ‖p₀.2 - q₀.2‖)]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- `contactReturnMap μ` ($\mu \ge 0$) is $\sqrt{2 (1 + \mu^2)}$-Lipschitz on `WithLp 2 (ℝ × E)`. -/
theorem lipschitzWith_contactReturnMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} (hμ : 0 ≤ μ) :
    LipschitzWith (Real.sqrt (2 * (1 + μ ^ 2))).toNNReal
      (fun p : WithLp 2 (ℝ × E) ↦ WithLp.toLp 2 (contactReturnMap μ (WithLp.ofLp p))) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact norm_contactReturnMap_sub_le_withLp hμ p q

end ContactConeProjection
end ReturnMapGeometry

/-! ### 2. Equivalence of IRM and Regularized Complementarity -/
section IRMRegularizedEquivalence

/-- Equivalence between `regNormalComplFun = 0` and the Simo–Laursen normal return map update. -/
theorem regNormalComplFun_eq_zero_iff (c lam_n_prev d_n gVal lam_n : ℝ) :
    regNormalComplFun c lam_n_prev d_n gVal lam_n = 0 ↔
      lam_n = normalReturnMap (trialNormalTraction c d_n gVal lam_n_prev) := by
  rw [regNormalComplFun_eq_sub_normalReturnMapMax, normalReturnMapMax_eq_normalReturnMap,
    sub_eq_zero]

/-- Equivalence between `regTangentialComplFun = 0` and `tangentialReturnMap` for $b \ge 0$. -/
theorem regTangentialComplFun_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {μ lam_n : ℝ} (hb : 0 ≤ frictionBound μ lam_n) (c : ℝ) (lam_tau_prev lam_tau v_tau : E) :
    regTangentialComplFun μ c lam_tau_prev lam_n lam_tau v_tau = 0 ↔
      lam_tau = tangentialReturnMap (frictionBound μ lam_n)
        (trialTangentialTraction c lam_tau_prev v_tau) := by
  set b := frictionBound μ lam_n; set v_tr := trialTangentialTraction c lam_tau_prev v_tau
  rcases eq_or_lt_of_le hb with hb0 | hb_pos
  · rw [regTangentialComplFun_def]
    change noContactChar b • lam_tau +
        (1 - noContactChar b) • (b • v_tr - max b ‖v_tr‖ • lam_tau) = 0 ↔
      lam_tau = tangentialReturnMap b v_tr
    rw [← hb0, tangentialReturnMap_zero_bound, noContactChar_zero, one_smul, sub_self, zero_smul,
      add_zero]
  · rw [regTangentialComplFun_def]
    change noContactChar b • lam_tau +
        (1 - noContactChar b) • (b • v_tr - max b ‖v_tr‖ • lam_tau) = 0 ↔
      lam_tau = tangentialReturnMap b v_tr
    rw [noContactChar_of_pos hb_pos, zero_smul, zero_add, sub_zero, one_smul]
    set m := max b ‖v_tr‖
    have hm_pos : 0 < m := lt_of_lt_of_le hb_pos (le_max_left b ‖v_tr‖)
    have htarget : (b / m) • v_tr = tangentialReturnMap b v_tr := by
      rcases le_or_gt ‖v_tr‖ b with hle | hgt
      · rw [show m = b from max_eq_left hle, div_self hb_pos.ne', one_smul,
          tangentialReturnMap_of_norm_le hle]
      · rw [show m = ‖v_tr‖ from max_eq_right hgt.le, tangentialReturnMap_of_lt_norm hgt]
    rw [← htarget, sub_eq_zero]
    refine ⟨fun heq ↦ ?_, fun hlam ↦ by rw [hlam, smul_smul, mul_div_cancel₀ b hm_pos.ne']⟩
    have hsmul : m⁻¹ • (b • v_tr) = m⁻¹ • (m • lam_tau) := congrArg (fun u : E ↦ m⁻¹ • u) heq
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul, ← div_eq_inv_mul] at hsmul
    exact hsmul.symm

/-- **Headline Equivalence Theorem**: for $\mu \ge 0$, `IsIRMStep` holds iff
`regularizedSystemResidual = 0`. -/
theorem isIRMStep_iff_regularizedSystemResidual_eq_zero {R GOut E : Type*} [Zero GOut]
    [NormedAddCommGroup E] [Module ℝ E]
    (G : R → ℝ × E → GOut) (d_n gVal : R → ℝ) (v_tau : R → E)
    {μ : ℝ} (hμ : 0 ≤ μ) (c : ℝ) (lam_prev : ℝ × E) (x_next : R × (ℝ × E)) :
    IsIRMStep G d_n gVal v_tau μ c lam_prev x_next ↔
      regularizedSystemResidual G d_n gVal v_tau μ c lam_prev x_next = 0 := by
  rw [isIRMStep_iff, regularizedSystemResidual_eq_zero_iff, Prod.ext_iff, contactReturnMap_fst,
    contactReturnMap_snd, regNormalComplFun_eq_zero_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
  · have hb : 0 ≤ frictionBound μ x_next.2.1 :=
      h1 ▸ frictionBound_nonneg hμ (normalReturnMap_nonpos _)
    rwa [regTangentialComplFun_eq_zero_iff hb, h1]
  · have hb : 0 ≤ frictionBound μ x_next.2.1 :=
      h1 ▸ frictionBound_nonneg hμ (normalReturnMap_nonpos _)
    rwa [regTangentialComplFun_eq_zero_iff hb, h1] at h2

/-- **Graph-to-function conversion**: fixed $(\lambda_{\mathrm{prev}}, d_n, g, v_\tau)$ uniquely
determines $\lambda = (\lambda_n, \lambda_\tau)$ via `regNormalComplFun = 0` and
`regTangentialComplFun = 0` ($\mu \ge 0$). -/
theorem existsUnique_regComplFun_eq_zero {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {μ : ℝ} (hμ : 0 ≤ μ) (c : ℝ) (lam_prev : ℝ × E) (d_n gVal : ℝ) (v_tau : E) :
    ∃! lam : ℝ × E, regNormalComplFun c lam_prev.1 d_n gVal lam.1 = 0 ∧
      regTangentialComplFun μ c lam_prev.2 lam.1 lam.2 v_tau = 0 := by
  refine ⟨contactReturnMap μ (trialNormalTraction c d_n gVal lam_prev.1,
      trialTangentialTraction c lam_prev.2 v_tau), ?_, ?_⟩
  · have hb := frictionBound_nonneg hμ
      (normalReturnMap_nonpos (trialNormalTraction c d_n gVal lam_prev.1))
    exact ⟨(regNormalComplFun_eq_zero_iff _ _ _ _ _).mpr rfl,
      (regTangentialComplFun_eq_zero_iff hb _ _ _ _).mpr rfl⟩
  · rintro ⟨lam_n, lam_tau⟩ ⟨hn, htau⟩
    have hn' : lam_n = normalReturnMap (trialNormalTraction c d_n gVal lam_prev.1) :=
      (regNormalComplFun_eq_zero_iff _ _ _ _ _).mp hn
    have hb : 0 ≤ frictionBound μ lam_n := hn' ▸ frictionBound_nonneg hμ (normalReturnMap_nonpos _)
    have htau' : lam_tau = tangentialReturnMap (frictionBound μ lam_n)
        (trialTangentialTraction c lam_prev.2 v_tau) :=
      (regTangentialComplFun_eq_zero_iff hb _ _ _ _).mp htau
    exact Prod.ext hn' (by rw [htau', hn', contactReturnMap_snd])

/-- At closed contact $d_n = g$, every $\lambda_n \le 0$ satisfies `normalComplFun = 0`. -/
theorem normalComplFun_eq_zero_of_closed_nonpos (c gVal : ℝ) {lam_n : ℝ} (hlam : lam_n ≤ 0) :
    normalComplFun c gVal gVal lam_n = 0 := by
  rw [normalComplFun_def, sub_self, mul_zero, sub_zero, max_eq_right (neg_nonneg.mpr hlam),
    add_neg_cancel]

/-- At closed stick ($d_n = g$, $v_\tau = 0$), the unregularized contact traction fiber is infinite.
-/
theorem infinite_unregularized_closed_contact_tractions {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] (μ c gVal : ℝ) :
    {lam : ℝ × E | normalComplFun c gVal gVal lam.1 = 0 ∧
      tangentialComplFun μ c lam.1 lam.2 0 = 0}.Infinite := by
  refine Infinite.mono (s := (fun t : ℝ ↦ (-t, (0 : E))) '' Ici (0 : ℝ)) ?_
    ((Ici_infinite (0 : ℝ)).image fun a _ b _ hab ↦ neg_injective (congrArg Prod.fst hab))
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨normalComplFun_eq_zero_of_closed_nonpos c gVal (neg_nonpos.mpr ht),
    tangentialComplFun_zero_traction_slip μ c (-t)⟩

end IRMRegularizedEquivalence

/-! ### 3. Implicit Uzawa Fixed-Point Exactness, Sequential Limits, and Compliance Rate -/
section UzawaExactnessAndRate

/-- Simo–Laursen / Alart–Curnier normal fixed-point equivalence ($c > 0$). -/
theorem normalReturnMap_trial_fixedPoint_iff {c : ℝ} (hc : 0 < c) (d_n gVal lam_n : ℝ) :
    lam_n = normalReturnMap (trialNormalTraction c d_n gVal lam_n) ↔
      IsNonpenetrating d_n gVal lam_n := by
  rw [isNonpenetrating_iff, trialNormalTraction_def]; refine ⟨fun hfp ↦ ?_, ?_⟩
  · have hle : lam_n ≤ 0 := hfp ▸ normalReturnMap_nonpos _
    rcases le_or_gt (lam_n + c * (d_n - gVal)) 0 with htr | htr
    · rw [normalReturnMap_of_nonpos htr] at hfp
      have hgap : d_n - gVal = 0 := by nlinarith
      exact ⟨by linarith, hle, by rw [hgap, mul_zero]⟩
    · rw [normalReturnMap_of_pos htr] at hfp; subst hfp; exact ⟨by nlinarith, le_rfl, zero_mul _⟩
  · rintro ⟨hgap, hlam, hcomp⟩
    rcases mul_eq_zero.mp hcomp with rfl | hgap0
    · rw [zero_add, normalReturnMap_eq_min_zero]; exact (min_eq_right (mul_nonneg hc.le hgap)).symm
    · rw [hgap0, mul_zero, add_zero, normalReturnMap_of_nonpos hlam]

/-- Simo–Laursen / Alart–Curnier tangential fixed-point equivalence ($\mu, c > 0, \lambda_n \le 0$).
-/
theorem tangentialReturnMap_trial_fixedPoint_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ c lam_n : ℝ} (hμ : 0 < μ) (hc : 0 < c) (hlam : lam_n ≤ 0)
    (lam_tau v_tau : E) :
    lam_tau = tangentialReturnMap (frictionBound μ lam_n)
        (trialTangentialTraction c lam_tau v_tau) ↔
      IsCoulombFriction μ lam_n lam_tau v_tau := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_neg
  · rw [frictionBound_zero_right, tangentialReturnMap_zero_bound,
      isCoulombFriction_zero_normal_iff]
  · set b := frictionBound μ lam_n; have hb : 0 < b := frictionBound_pos hμ hlam_neg
    set v_tr := trialTangentialTraction c lam_tau v_tau with hv_tr_def
    rw [isCoulombFriction_iff]; constructor
    · intro hfp; refine ⟨fun h0 ↦ absurd h0 hlam_neg.ne, fun _ ↦ ?_⟩
      have hnorm : ‖lam_tau‖ ≤ -μ * lam_n := by
        rw [hfp]; simpa [b, frictionBound_def] using norm_tangentialReturnMap_le hb.le v_tr
      refine ⟨hnorm, fun hlt ↦ ?_, fun heq ↦ ?_⟩
      · have hv_le : ‖v_tr‖ ≤ b := by
          by_contra hgt; have hgt' := lt_of_not_ge hgt
          have hn : ‖lam_tau‖ = b := by
            rw [hfp, tangentialReturnMap_of_lt_norm hgt', norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos hb (hb.trans hgt')), div_mul_cancel₀ b (hb.trans hgt').ne']
          linarith [show b = -μ * lam_n from rfl]
        rw [tangentialReturnMap_of_norm_le hv_le, hv_tr_def, trialTangentialTraction_def] at hfp
        exact (smul_eq_zero.mp (add_eq_left.mp hfp.symm)).resolve_left hc.ne'
      · rcases le_or_gt ‖v_tr‖ b with hv_le | hv_gt
        · rw [tangentialReturnMap_of_norm_le hv_le, hv_tr_def, trialTangentialTraction_def] at hfp
          have hc0 : c • v_tau = 0 := add_eq_left.mp hfp.symm
          exact ⟨0, le_rfl, by rw [zero_smul, (smul_eq_zero.mp hc0).resolve_left hc.ne']⟩
        · rw [tangentialReturnMap_of_lt_norm hv_gt] at hfp
          have hv_pos : 0 < ‖v_tr‖ := hb.trans hv_gt
          have hprod1 : (‖v_tr‖ / b) * (b / ‖v_tr‖) = 1 := by field_simp [hb.ne', hv_pos.ne']
          have hv_eq : v_tr = (‖v_tr‖ / b) • lam_tau := by rw [hfp, smul_smul, hprod1, one_smul]
          have hsub : c • v_tau = (‖v_tr‖ / b - 1) • lam_tau := by
            rw [sub_smul, one_smul, ← hv_eq, hv_tr_def, trialTangentialTraction_def,
              add_sub_cancel_left]
          refine ⟨(‖v_tr‖ / b - 1) / c,
              div_nonneg (sub_nonneg.mpr ((one_le_div hb).mpr hv_gt.le)) hc.le, ?_⟩
          have hsmul : c⁻¹ • (c • v_tau) = c⁻¹ • ((‖v_tr‖ / b - 1) • lam_tau) :=
            congrArg (fun u : E ↦ c⁻¹ • u) hsub
          rwa [smul_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, ← div_eq_inv_mul] at hsmul
    · intro hcoul; obtain ⟨hle, hstick, hslip⟩ := hcoul.2 hlam_neg.ne
      have hle' : ‖lam_tau‖ ≤ b := hle
      rcases lt_or_eq_of_le hle' with hlt | heq
      · rw [hv_tr_def, hstick hlt, trialTangentialTraction_zero_slip]
        exact (tangentialReturnMap_of_norm_le hlt.le).symm
      · obtain ⟨ζ, hζ, rfl⟩ := hslip heq
        have htr_eq : v_tr = (1 + c * ζ) • lam_tau := by
          rw [hv_tr_def, trialTangentialTraction_def, smul_smul, add_smul, one_smul]
        have h1pos : 0 < 1 + c * ζ := by nlinarith
        have htr_norm : ‖v_tr‖ = (1 + c * ζ) * b := by
          rw [htr_eq, norm_smul, Real.norm_eq_abs, abs_of_pos h1pos, heq]
        rcases eq_or_lt_of_le hζ with rfl | hζ_pos
        · simp only [mul_zero, add_zero, one_smul] at htr_eq
          rw [htr_eq, tangentialReturnMap_of_norm_le heq.le]
        · have hgt : b < ‖v_tr‖ := by rw [htr_norm]; linarith [mul_pos (mul_pos hc hζ_pos) hb]
          rw [tangentialReturnMap_of_lt_norm hgt, htr_norm, htr_eq, smul_smul]
          have hfac : b / ((1 + c * ζ) * b) * (1 + c * ζ) = 1 := by field_simp [h1pos.ne', hb.ne']
          rw [hfac, one_smul]

/-- Coupled Simo–Laursen / Alart–Curnier fixed-point theorem ($\mu > 0$, $c > 0$). -/
theorem contactReturnMap_trial_fixedPoint_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ c : ℝ} (hμ : 0 < μ) (hc : 0 < c) (d_n gVal lam_n : ℝ)
    (lam_tau v_tau : E) :
    (lam_n, lam_tau) = contactReturnMap μ
        (trialNormalTraction c d_n gVal lam_n, trialTangentialTraction c lam_tau v_tau) ↔
      IsNonpenetrating d_n gVal lam_n ∧ IsCoulombFriction μ lam_n lam_tau v_tau := by
  rw [Prod.ext_iff, contactReturnMap_fst, contactReturnMap_snd]
  refine ⟨fun ⟨hn, htau⟩ ↦ ?_, fun ⟨hn, htau⟩ ↦ ?_⟩
  · have hnp := (normalReturnMap_trial_fixedPoint_iff hc d_n gVal lam_n).mp hn; rw [← hn] at htau
    exact ⟨hnp, (tangentialReturnMap_trial_fixedPoint_iff hμ hc hnp.2.1 lam_tau v_tau).mp htau⟩
  · have hn' := (normalReturnMap_trial_fixedPoint_iff hc d_n gVal lam_n).mpr hn
    exact ⟨hn', hn' ▸ (tangentialReturnMap_trial_fixedPoint_iff hμ hc hn.2.1 _ _).mpr htau⟩

/-- Fixed-point exactness of an IRM step at $x$ ($\mu \ge 0$). -/
theorem isIRMStep_self_iff_fullSystemResidual {R GOut E : Type*} [Zero GOut]
    [NormedAddCommGroup E] [Module ℝ E] (G : R → ℝ × E → GOut) (d_n gVal : R → ℝ) (v_tau : R → E)
    {μ : ℝ} (hμ : 0 ≤ μ) (c : ℝ) (x : R × (ℝ × E)) :
    IsIRMStep G d_n gVal v_tau μ c x.2 x ↔
      fullSystemResidual (fun y : R × (ℝ × E) ↦ G y.1 y.2) (fun y ↦ d_n y.1)
        (fun y ↦ gVal y.1) (fun y ↦ y.2.1) (fun y ↦ y.2.2) (fun y ↦ v_tau y.1) μ c x = 0 := by
  rw [isIRMStep_iff_regularizedSystemResidual_eq_zero G d_n gVal v_tau hμ c x.2 x,
    regularizedSystemResidual_self]

private lemma continuous_normalReturnMap : Continuous normalReturnMap := by
  rw [show normalReturnMap = fun x : ℝ ↦ min x 0 from funext normalReturnMap_eq_min_zero]
  exact continuous_id.min continuous_const

private lemma continuous_contactReturnMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ} (hμ : 0 ≤ μ) : Continuous (contactReturnMap μ : ℝ × E → ℝ × E) := by
  rw [continuous_iff_continuousAt]; intro p₀
  refine ((continuous_normalReturnMap.comp continuous_fst).continuousAt).prodMk ?_
  set bf : ℝ × E → ℝ := fun p ↦ frictionBound μ (normalReturnMap p.1)
  have hbf_cont : Continuous bf := by
    rw [show bf = fun p ↦ -μ * normalReturnMap p.1 from funext fun _ ↦ frictionBound_def _ _]
    exact continuous_const.mul (continuous_normalReturnMap.comp continuous_fst)
  have hbf_nn : ∀ p, 0 ≤ bf p := fun p ↦ frictionBound_nonneg hμ (normalReturnMap_nonpos p.1)
  rcases eq_or_lt_of_le (hbf_nn p₀) with hb0 | hb_pos
  · rw [ContinuousAt, show tangentialReturnMap (bf p₀) p₀.2 = 0 by
      rw [← hb0, tangentialReturnMap_zero_bound]]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun p ↦ ?_) (hb0 ▸ (hbf_cont.continuousAt (x := p₀)).tendsto))
    rw [sub_zero]; exact norm_tangentialReturnMap_le (hbf_nn p) p.2
  · have hev : (fun p : ℝ × E ↦ tangentialReturnMap (bf p) p.2) =ᶠ[𝓝 p₀]
        fun p : ℝ × E ↦ (bf p / max (bf p) ‖p.2‖) • p.2 := by
      filter_upwards [hbf_cont.continuousAt (Ioi_mem_nhds hb_pos)] with p hp
      rcases le_or_gt ‖p.2‖ (bf p) with hle | hgt
      · rw [tangentialReturnMap_of_norm_le hle, max_eq_left hle, div_self hp.ne', one_smul]
      · rw [tangentialReturnMap_of_lt_norm hgt, max_eq_right hgt.le]
    exact (((hbf_cont.continuousAt.div (hbf_cont.continuousAt.max continuous_snd.norm.continuousAt)
      (lt_of_lt_of_le hb_pos (le_max_left _ _)).ne').smul continuous_snd.continuousAt)).congr
      hev.symm

/-- **Sequential Uzawa Exactness** for $0 < c_{\min} \le c^{(k)} \le c_{\max}$. -/
theorem irm_tendsto_exact_contact_and_residual {R GOut E : Type*}
    [TopologicalSpace R] [TopologicalSpace GOut] [T2Space GOut] [Zero GOut]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : R → ℝ × E → GOut} {d_n gVal : R → ℝ} {v_tau : R → E}
    {μ cMin cMax : ℝ} {cSeq : ℕ → ℝ} {xSeq : ℕ → R × (ℝ × E)} {xStar : R × (ℝ × E)}
    (hμ : 0 < μ) (hcMin : 0 < cMin) (hcBound : ∀ k, cMin ≤ cSeq k ∧ cSeq k ≤ cMax)
    (hStep : ∀ k, IsIRMStep G d_n gVal v_tau μ (cSeq k) (xSeq k).2 (xSeq (k + 1)))
    (hxLim : Tendsto xSeq atTop (𝓝 xStar))
    (hGCont : ContinuousAt (fun x : R × (ℝ × E) ↦ G x.1 x.2) xStar)
    (hdCont : ContinuousAt d_n xStar.1) (hgCont : ContinuousAt gVal xStar.1)
    (hvCont : ContinuousAt v_tau xStar.1) :
    G xStar.1 xStar.2 = 0 ∧ IsNonpenetrating (d_n xStar.1) (gVal xStar.1) xStar.2.1 ∧
      IsCoulombFriction μ xStar.2.1 xStar.2.2 (v_tau xStar.1) ∧
      ∀ c > 0, fullSystemResidual (fun y : R × (ℝ × E) ↦ G y.1 y.2) (fun y ↦ d_n y.1)
        (fun y ↦ gVal y.1) (fun y ↦ y.2.1) (fun y ↦ y.2.2) (fun y ↦ v_tau y.1) μ c xStar = 0 := by
  have hxNext := hxLim.comp (tendsto_add_atTop_nat 1)
  have hGStar : G xStar.1 xStar.2 = 0 := tendsto_nhds_unique (hGCont.tendsto.comp hxNext)
    (tendsto_const_nhds.congr fun k ↦ ((hStep k).1).symm)
  obtain ⟨cStar, hcStar_mem, φ, hφ, hcLim⟩ := isCompact_Icc.tendsto_subseq (fun k ↦ hcBound k)
  have hcStar_pos : 0 < cStar := lt_of_lt_of_le hcMin hcStar_mem.1
  have hxSub := hxLim.comp hφ.tendsto_atTop; have hxSubNext := hxNext.comp hφ.tendsto_atTop
  have htr1 : Tendsto (fun j ↦ trialNormalTraction (cSeq (φ j)) (d_n (xSeq (φ j + 1)).1)
      (gVal (xSeq (φ j + 1)).1) (xSeq (φ j)).2.1) atTop
      (𝓝 (trialNormalTraction cStar (d_n xStar.1) (gVal xStar.1) xStar.2.1)) := by
    simp only [trialNormalTraction_def]
    exact ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hxSub).add
      (hcLim.mul (((hdCont.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hxSubNext)).sub
        (hgCont.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hxSubNext)))))
  have htr2 : Tendsto (fun j ↦ trialTangentialTraction (cSeq (φ j)) (xSeq (φ j)).2.2
      (v_tau (xSeq (φ j + 1)).1)) atTop
      (𝓝 (trialTangentialTraction cStar xStar.2.2 (v_tau xStar.1))) := by
    simp only [trialTangentialTraction_def]
    exact ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hxSub).add
      (hcLim.smul (hvCont.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hxSubNext)))
  have hfp : xStar.2 = contactReturnMap μ
      (trialNormalTraction cStar (d_n xStar.1) (gVal xStar.1) xStar.2.1,
        trialTangentialTraction cStar xStar.2.2 (v_tau xStar.1)) :=
    tendsto_nhds_unique (continuous_snd.continuousAt.tendsto.comp hxSubNext)
      (((continuous_contactReturnMap hμ.le).continuousAt.tendsto.comp
        (htr1.prodMk_nhds htr2)).congr fun j ↦ ((hStep (φ j)).2).symm)
  obtain ⟨hnp, hcoul⟩ :=
    (contactReturnMap_trial_fixedPoint_iff hμ hcStar_pos (d_n xStar.1) (gVal xStar.1)
      xStar.2.1 xStar.2.2 (v_tau xStar.1)).mp (Prod.ext (congrArg Prod.fst hfp)
        (congrArg Prod.snd hfp))
  refine ⟨hGStar, hnp, hcoul, fun c hc ↦ (fullSystemResidual_eq_zero_iff _ _ _ _ _ _ _ _ _).mpr
    ⟨hGStar, (normalComplFun_eq_zero_iff_isNonpenetrating hc _ _ _).mpr hnp,
      (tangentialComplFun_eq_zero_iff_isCoulombFriction hμ hc hnp.2.1 _ _).mpr hcoul⟩⟩

/-- Contraction factor $K_n / (K_n + c)$ of one implicit Uzawa update on compliant contact. -/
def uzawaContractionFactor (K_n c : ℝ) : ℝ := K_n / (K_n + c)
theorem uzawaContractionFactor_def (K_n c : ℝ) :
    uzawaContractionFactor K_n c = K_n / (K_n + c) := rfl

/-- One-step implicit Uzawa normal traction update $(K_n \lambda_n^{(k)} + c \sigma_0) / (K_n + c)$.
-/
def uzawaCompliantUpdate (K_n c σ₀ lam_prev : ℝ) : ℝ := (K_n * lam_prev + c * σ₀) / (K_n + c)
theorem uzawaCompliantUpdate_def (K_n c σ₀ lam_prev : ℝ) :
    uzawaCompliantUpdate K_n c σ₀ lam_prev = (K_n * lam_prev + c * σ₀) / (K_n + c) := rfl

/-- Unique solution of the implicit Uzawa step on compliant closed contact. -/
theorem uzawaCompliantUpdate_solves_irm {K_n c σ₀ gVal lam_prev : ℝ}
    (hK : 0 < K_n) (hc : 0 < c) (hσ : σ₀ ≤ 0) (hlam : lam_prev ≤ 0) (d_n lam_next : ℝ) :
    (K_n * (d_n - gVal) + lam_next = σ₀ ∧
      lam_next = normalReturnMap (trialNormalTraction c d_n gVal lam_prev)) ↔
      lam_next = uzawaCompliantUpdate K_n c σ₀ lam_prev ∧
        d_n = gVal + (σ₀ - uzawaCompliantUpdate K_n c σ₀ lam_prev) / K_n := by
  have hKc : 0 < K_n + c := by linarith
  have hnum_le : K_n * lam_prev + c * σ₀ ≤ 0 := by nlinarith
  refine ⟨fun ⟨heq, hrm⟩ ↦ ?_, ?_⟩
  · have htr_le : trialNormalTraction c d_n gVal lam_prev ≤ 0 := by
      by_contra hpos; have hpos' := lt_of_not_ge hpos
      rw [normalReturnMap_of_pos hpos'] at hrm; rw [hrm, add_zero] at heq
      rw [trialNormalTraction_def] at hpos'; nlinarith
    rw [normalReturnMap_of_nonpos htr_le, trialNormalTraction_def] at hrm
    have hd : d_n - gVal = (σ₀ - lam_next) / K_n := (eq_div_iff hK.ne').mpr (by linarith)
    have hlam_eq : lam_next = uzawaCompliantUpdate K_n c σ₀ lam_prev := by
      rw [uzawaCompliantUpdate_def, eq_div_iff hKc.ne']; rw [hd] at hrm
      have hmul : K_n * lam_next = K_n * (lam_prev + c * ((σ₀ - lam_next) / K_n)) :=
        congrArg (fun x ↦ K_n * x) hrm
      have hcancel : K_n * (lam_prev + c * ((σ₀ - lam_next) / K_n)) =
          K_n * lam_prev + c * (σ₀ - lam_next) := by field_simp [hK.ne']
      linarith
    exact ⟨hlam_eq, by linarith [hlam_eq ▸ hd]⟩
  · rintro ⟨rfl, rfl⟩
    have hd_sub : gVal + (σ₀ - uzawaCompliantUpdate K_n c σ₀ lam_prev) / K_n - gVal =
        (σ₀ - uzawaCompliantUpdate K_n c σ₀ lam_prev) / K_n := by ring
    refine ⟨by rw [hd_sub, mul_div_cancel₀ _ hK.ne']; ring, ?_⟩
    have htr_eq : trialNormalTraction c
        (gVal + (σ₀ - uzawaCompliantUpdate K_n c σ₀ lam_prev) / K_n) gVal lam_prev =
        uzawaCompliantUpdate K_n c σ₀ lam_prev := by
      rw [trialNormalTraction_def, hd_sub, uzawaCompliantUpdate_def]
      field_simp [hK.ne', hKc.ne']; ring
    have hle : uzawaCompliantUpdate K_n c σ₀ lam_prev ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum_le hKc.le
    rw [htr_eq, normalReturnMap_of_nonpos hle]

/-- Exact one-step error identity for `uzawaCompliantUpdate`. -/
theorem uzawaCompliantUpdate_sub_eq (K_n c σ₀ lam_prev : ℝ) (hKc : K_n + c ≠ 0) :
    uzawaCompliantUpdate K_n c σ₀ lam_prev - σ₀ =
      uzawaContractionFactor K_n c * (lam_prev - σ₀) := by
  rw [uzawaCompliantUpdate_def, uzawaContractionFactor_def]; field_simp [hKc]; ring

/-- Strict bounds $0 < K_n / (K_n + c) < 1$ for $K_n > 0$ and $c > 0$. -/
theorem uzawaContractionFactor_mem_Ioo {K_n c : ℝ} (hK : 0 < K_n) (hc : 0 < c) :
    0 < uzawaContractionFactor K_n c ∧ uzawaContractionFactor K_n c < 1 := by
  rw [uzawaContractionFactor_def]
  exact ⟨div_pos hK (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Q-linear convergence of iterated implicit Uzawa updates with exact rate $K_n / (K_n + c)$. -/
theorem convergesQLinearlyTo_uzawaCompliantIter {K_n c : ℝ} (hK : 0 < K_n) (hc : 0 < c)
    (σ₀ lam₀ : ℝ) :
    Optimization.ConvergesQLinearlyTo
      (fun k : ℕ ↦ (uzawaCompliantUpdate K_n c σ₀)^[k] lam₀) σ₀ (uzawaContractionFactor K_n c) := by
  obtain ⟨hr0, hr1⟩ := uzawaContractionFactor_mem_Ioo hK hc
  rw [Optimization.convergesQLinearlyTo_iff]; refine ⟨hr0, hr1, .of_forall fun k ↦ ?_⟩
  rw [Function.iterate_succ_apply', Real.dist_eq, Real.dist_eq,
    uzawaCompliantUpdate_sub_eq K_n c σ₀ _ (by linarith), abs_mul, abs_of_pos hr0]

/-- `uzawaContractionFactor K_n` is strictly decreasing on $(0, \infty)$ for $K_n > 0$. -/
theorem strictAntiOn_uzawaContractionFactor {K_n : ℝ} (hK : 0 < K_n) :
    StrictAntiOn (uzawaContractionFactor K_n) (Ioi 0) := fun c₁ hc₁ c₂ hc₂ hlt ↦ by
  have hd₁ : 0 < K_n + c₁ := by linarith [mem_Ioi.mp hc₁]
  have hd₂ : 0 < K_n + c₂ := by linarith [mem_Ioi.mp hc₂]
  rw [uzawaContractionFactor_def, uzawaContractionFactor_def, div_lt_div_iff₀ hd₂ hd₁]; nlinarith

/-- Slow-convergence limit $K_n / (K_n + c) \to 1$ as $c \to 0^+$ ($K_n > 0$). -/
theorem tendsto_uzawaContractionFactor_nhdsGT_zero {K_n : ℝ} (hK : 0 < K_n) :
    Tendsto (uzawaContractionFactor K_n) (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt (uzawaContractionFactor K_n) 0 :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by linarith)
  have hval : uzawaContractionFactor K_n 0 = 1 := by
    rw [uzawaContractionFactor_def, add_zero, div_self hK.ne']
  exact (hval ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds

/-- Fast-contraction limit $K_n / (K_n + c) \to 0$ as $c \to +\infty$. -/
theorem tendsto_uzawaContractionFactor_atTop (K_n : ℝ) :
    Tendsto (uzawaContractionFactor K_n) atTop (𝓝 0) := by
  have heq : uzawaContractionFactor K_n = fun c ↦ K_n * (c + K_n)⁻¹ := by
    ext c; rw [uzawaContractionFactor_def, add_comm, div_eq_mul_inv]
  rw [heq, show (0 : ℝ) = K_n * 0 by ring]
  exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ K_n tendsto_id))

end UzawaExactnessAndRate

/-! ### 4. Asymptotic $c \to \infty$ Analysis: Counterexamples, Rescaled Limits, and Zero Sets -/

section AsymptoticAugmentationLimits
private lemma abs_max_sub_max_le (a x y : ℝ) : |max a x - max a y| ≤ |x - y| := by
  rcases le_total a x with hax | hxa <;> rcases le_total a y with hay | hya
  · rw [max_eq_right hax, max_eq_right hay]
  · rw [max_eq_right hax, max_eq_left hya, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hxa, max_eq_right hay, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_left hxa, max_eq_left hya, sub_self, abs_zero]; exact abs_nonneg _
/-- Closed-contact normal lag witness: `regNormalComplFun = 1` whereas `normalComplFun = 0`. -/
theorem regNormalComplFun_closed_lag_witness (c gVal : ℝ) :
    regNormalComplFun c (-2) gVal gVal (-1) = 1 ∧ normalComplFun c gVal gVal (-1) = 0 := by
  refine ⟨?_, normalComplFun_eq_zero_of_closed_nonpos c gVal (by norm_num)⟩
  rw [regNormalComplFun_def, sub_self, mul_zero, sub_zero]; norm_num
/-- Disproof of unscaled pointwise convergence of `regNormalComplFun` as $c \to +\infty$. -/
theorem not_tendsto_regNormalComplFun_sub_normalComplFun_atTop (gVal : ℝ) :
    ¬ Tendsto (fun c : ℝ ↦
        regNormalComplFun c (-2) gVal gVal (-1) - normalComplFun c gVal gVal (-1))
      atTop (𝓝 0) := by
  intro hlim
  have hconst : (fun c : ℝ ↦
      regNormalComplFun c (-2) gVal gVal (-1) - normalComplFun c gVal gVal (-1)) = fun _ ↦ 1 := by
    ext c; obtain ⟨h1, h2⟩ := regNormalComplFun_closed_lag_witness c gVal; linarith
  rw [hconst] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
/-- Disproof of unscaled pointwise convergence of `regTangentialComplFun` as $c \to +\infty$ on
strictly feasible stick tractions inside the Coulomb disk of radius $b = 1$. -/
theorem not_tendsto_regTangentialComplFun_sub_tangentialComplFun_atTop :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let lam_prev : EuclideanSpace ℝ (Fin 2) := (3 / 4 : ℝ) • e₀
    let lam_tau : EuclideanSpace ℝ (Fin 2) := (1 / 4 : ℝ) • e₀
    ‖lam_prev‖ < frictionBound (1 / 2) (-2) ∧ ‖lam_tau‖ < frictionBound (1 / 2) (-2) ∧
      (∀ c : ℝ, regTangentialComplFun (1 / 2) c lam_prev (-2) lam_tau 0 =
          frictionBound (1 / 2) (-2) • (lam_prev - lam_tau) ∧
        regTangentialComplFun (1 / 2) c lam_prev (-2) lam_tau 0 = (1 / 2 : ℝ) • e₀ ∧
        tangentialComplFun (1 / 2) c (-2) lam_tau 0 = 0) ∧
      ¬ Tendsto (fun c : ℝ ↦ regTangentialComplFun (1 / 2) c lam_prev (-2) lam_tau 0 -
          tangentialComplFun (1 / 2) c (-2) lam_tau 0) atTop (𝓝 0) := by
  intro e₀ lam_prev lam_tau
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hprev_norm : ‖lam_prev‖ = 3 / 4 := by rw [norm_smul, he₀_norm, Real.norm_eq_abs]; norm_num
  have htau_norm : ‖lam_tau‖ = 1 / 4 := by rw [norm_smul, he₀_norm, Real.norm_eq_abs]; norm_num
  have hfb : frictionBound (1 / 2) (-2) = 1 := by rw [frictionBound_def]; norm_num
  have hdiff : frictionBound (1 / 2) (-2) • (lam_prev - lam_tau) = (1 / 2 : ℝ) • e₀ := by
    rw [hfb, one_smul]; simp only [lam_prev, lam_tau, ← sub_smul]; norm_num
  have hval : ∀ c : ℝ,
      regTangentialComplFun (1 / 2) c lam_prev (-2) lam_tau 0 = (1 / 2 : ℝ) • e₀ ∧
        tangentialComplFun (1 / 2) c (-2) lam_tau 0 = 0 := fun c ↦ ⟨by
    rw [regTangentialComplFun_def]
    change noContactChar (frictionBound (1 / 2) (-2)) • lam_tau +
      (1 - noContactChar (frictionBound (1 / 2) (-2))) •
        (frictionBound (1 / 2) (-2) • (lam_prev + c • 0) -
          max (frictionBound (1 / 2) (-2)) ‖lam_prev + c • 0‖ • lam_tau) = (1 / 2 : ℝ) • e₀
    rw [hfb, noContactChar_of_pos one_pos, zero_smul, zero_add, sub_zero, one_smul, smul_zero,
      add_zero, hprev_norm, max_eq_left (by norm_num : (3 / 4 : ℝ) ≤ 1), one_smul, one_smul]
    simp only [lam_prev, lam_tau, ← sub_smul]; norm_num,
    by rw [tangentialComplFun_of_frictionBound_ne_zero (by linarith [hfb]), hfb, smul_zero,
        add_zero, htau_norm, max_eq_left (by norm_num : (1 / 4 : ℝ) ≤ 1), sub_self]⟩
  refine ⟨by linarith, by linarith, fun c ↦ ⟨by rw [(hval c).1, hdiff], (hval c).1, (hval c).2⟩,
    fun hlim ↦ ?_⟩
  have hconst : (fun c : ℝ ↦ regTangentialComplFun (1 / 2) c lam_prev (-2) lam_tau 0 -
      tangentialComplFun (1 / 2) c (-2) lam_tau 0) = fun _ ↦ (1 / 2 : ℝ) • e₀ := by
    ext c i; rw [(hval c).1, (hval c).2, sub_zero]
  have h0 : (1 / 2 : ℝ) • e₀ = 0 := tendsto_nhds_unique tendsto_const_nhds (hconst ▸ hlim)
  have hn0 : ‖(1 / 2 : ℝ) • e₀‖ = 1 / 2 := by rw [norm_smul, he₀_norm, Real.norm_eq_abs]; norm_num
  rw [h0, norm_zero] at hn0; norm_num at hn0
/-- Under interpenetration $d_n < g$, `regNormalComplFun` diverges to $+\infty$. -/
theorem tendsto_regNormalComplFun_atTop_of_lt {d_n gVal : ℝ} (hlt : d_n < gVal)
    (lam_n_prev lam_n : ℝ) :
    Tendsto (fun c : ℝ ↦ regNormalComplFun c lam_n_prev d_n gVal lam_n) atTop atTop := by
  refine tendsto_atTop_mono (fun c ↦ ?_) (tendsto_atTop_add_const_left _ (lam_n - lam_n_prev)
    (tendsto_id.atTop_mul_const (sub_pos.mpr hlt)))
  dsimp only [id]; rw [regNormalComplFun_def]
  linarith [le_max_right (0 : ℝ) (-lam_n_prev - c * (d_n - gVal))]
/-- **Repaired Theorem A (Normal $1/c$-rescaled bound)**: $O(1/c)$ normal lag bound. -/
theorem abs_one_div_mul_regNormalComplFun_sub_le {c : ℝ} (hc : 0 < c)
    (lam_n_prev d_n gVal lam_n : ℝ) :
    |(1 / c) * regNormalComplFun c lam_n_prev d_n gVal lam_n -
        (1 / c) * normalComplFun c d_n gVal lam_n| ≤ |lam_n - lam_n_prev| / c := by
  rw [← mul_sub, regNormalComplFun_def, normalComplFun_def, add_sub_add_left_eq_sub, abs_mul,
    abs_of_pos (one_div_pos.mpr hc), one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right
    ((abs_max_sub_max_le 0 _ _).trans (le_of_eq (congrArg abs (by ring)))) hc.le
/-- As $c \to +\infty$, $(1 / c)\mathcal{C}_n^{(k)} - (1 / c)\mathcal{C}_n \to 0$. -/
theorem tendsto_one_div_mul_regNormalComplFun_sub_atTop (lam_n_prev d_n gVal lam_n : ℝ) :
    Tendsto (fun c : ℝ ↦ (1 / c) * regNormalComplFun c lam_n_prev d_n gVal lam_n -
        (1 / c) * normalComplFun c d_n gVal lam_n) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun c hc ↦ ?_)
    (by simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := |lam_n - lam_n_prev|)).mul tendsto_inv_atTop_zero)
  rw [sub_zero, Real.norm_eq_abs]; exact abs_one_div_mul_regNormalComplFun_sub_le hc _ _ _ _
/-- Exact rescaled penalty limit $(1 / c) \mathcal{C}_n^{(k)} \to \max(0, -(d_n - g))$. -/
theorem tendsto_one_div_mul_regNormalComplFun_atTop (lam_n_prev d_n gVal lam_n : ℝ) :
    Tendsto (fun c : ℝ ↦ (1 / c) * regNormalComplFun c lam_n_prev d_n gVal lam_n)
      atTop (𝓝 (max 0 (-(d_n - gVal)))) := by
  have hev : (fun c : ℝ ↦ (1 / c) * regNormalComplFun c lam_n_prev d_n gVal lam_n) =ᶠ[atTop]
      fun c : ℝ ↦ lam_n * c⁻¹ + max 0 (-lam_n_prev * c⁻¹ - (d_n - gVal)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    rw [regNormalComplFun_def, mul_add, mul_max_of_nonneg _ _ (one_div_nonneg.mpr hc.le), mul_zero,
      show 1 / c * lam_n = lam_n * c⁻¹ by ring,
      show 1 / c * (-lam_n_prev - c * (d_n - gVal)) = -lam_n_prev * c⁻¹ - (d_n - gVal) by
        field_simp [hc.ne']]
  have ht1 : Tendsto (fun c : ℝ ↦ lam_n * c⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := lam_n)).mul tendsto_inv_atTop_zero
  have ht2 : Tendsto (fun c : ℝ ↦ -lam_n_prev * c⁻¹ - (d_n - gVal)) atTop (𝓝 (0 - (d_n - gVal))) :=
    ((by simpa using (tendsto_const_nhds (x := -lam_n_prev)).mul tendsto_inv_atTop_zero :
      Tendsto (fun c : ℝ ↦ -lam_n_prev * c⁻¹) atTop (𝓝 0))).sub (tendsto_const_nhds (x := _))
  rw [tendsto_congr' hev, show max 0 (-(d_n - gVal)) = 0 + max 0 (0 - (d_n - gVal)) by simp]
  exact ht1.add (tendsto_const_nhds.max ht2)
/-- **Repaired Theorem A (Tangential $1/c$-rescaled bound)**: $O(1/c)$ tangential lag bound. -/
theorem norm_one_div_smul_regTangentialComplFun_sub_le {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c)
    (μ : ℝ) (lam_tau_prev : E) (lam_n : ℝ) (lam_tau v_tau : E) :
    ‖(1 / c) • regTangentialComplFun μ c lam_tau_prev lam_n lam_tau v_tau -
        (1 / c) • tangentialComplFun μ c lam_n lam_tau v_tau‖ ≤
      ((|frictionBound μ lam_n| + ‖lam_tau‖) * ‖lam_tau - lam_tau_prev‖) / c := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hc), one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hc.le
  set b := frictionBound μ lam_n
  by_cases hb0 : b = 0
  · rw [regTangentialComplFun_def, tangentialComplFun_of_frictionBound_eq_zero hb0]
    dsimp only; rw [show frictionBound μ lam_n = 0 from hb0, noContactChar_zero, one_smul,
      sub_self, zero_smul, add_zero, sub_self, norm_zero]; positivity
  · rw [regTangentialComplFun_def, tangentialComplFun_of_frictionBound_ne_zero hb0]
    change ‖(noContactChar b • lam_tau +
        (1 - noContactChar b) • (b • (lam_tau_prev + c • v_tau) -
          max b ‖lam_tau_prev + c • v_tau‖ • lam_tau)) -
        (b • (lam_tau + c • v_tau) - max b ‖lam_tau + c • v_tau‖ • lam_tau)‖ ≤ _
    rw [noContactChar_of_ne_zero hb0, zero_smul, zero_add, sub_zero, one_smul]
    have hrew : (b • (lam_tau_prev + c • v_tau) - max b ‖lam_tau_prev + c • v_tau‖ • lam_tau) -
        (b • (lam_tau + c • v_tau) - max b ‖lam_tau + c • v_tau‖ • lam_tau) =
        b • (lam_tau_prev - lam_tau) -
          (max b ‖lam_tau_prev + c • v_tau‖ - max b ‖lam_tau + c • v_tau‖) • lam_tau := by
      have hb_diff : b • (lam_tau_prev + c • v_tau) - b • (lam_tau + c • v_tau) =
          b • (lam_tau_prev - lam_tau) := by rw [← smul_sub, add_sub_add_right_eq_sub]
      rw [sub_sub_sub_comm, hb_diff, sub_smul]
    rw [hrew]; refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_sub_rev lam_tau_prev lam_tau]
    have hmax : |max b ‖lam_tau_prev + c • v_tau‖ - max b ‖lam_tau + c • v_tau‖| ≤
        ‖lam_tau - lam_tau_prev‖ :=
      (abs_max_sub_max_le b _ _).trans ((abs_norm_sub_norm_le _ _).trans_eq
        (by rw [add_sub_add_right_eq_sub, norm_sub_rev]))
    nlinarith [norm_nonneg lam_tau]
/-- As $c \to +\infty$, $(1 / c)\mathcal{C}_\tau^{(k)} - (1 / c)\mathcal{C}_\tau \to 0$. -/
theorem tendsto_one_div_smul_regTangentialComplFun_sub_atTop {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℝ) (lam_tau_prev : E) (lam_n : ℝ) (lam_tau v_tau : E) :
    Tendsto (fun c : ℝ ↦ (1 / c) • regTangentialComplFun μ c lam_tau_prev lam_n lam_tau v_tau -
        (1 / c) • tangentialComplFun μ c lam_n lam_tau v_tau) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set M := (|frictionBound μ lam_n| + ‖lam_tau‖) * ‖lam_tau - lam_tau_prev‖
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun c hc ↦ ?_)
    (by simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := M)).mul tendsto_inv_atTop_zero)
  rw [sub_zero]; exact norm_one_div_smul_regTangentialComplFun_sub_le hc μ _ _ _ _
/-- Regularized contact zero set at augmentation parameter $c$ and previous traction. -/
def regContactZeroSet {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (μ c : ℝ) (lam_prev : ℝ × E) : Set (ℝ × ℝ × ℝ × E × E) :=
  {z | regNormalComplFun c lam_prev.1 z.1 z.2.1 z.2.2.1 = 0 ∧
    regTangentialComplFun μ c lam_prev.2 z.2.2.1 z.2.2.2.1 z.2.2.2.2 = 0}
theorem regContactZeroSet_def {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (μ c : ℝ) (lam_prev : ℝ × E) : regContactZeroSet μ c lam_prev =
      {z | regNormalComplFun c lam_prev.1 z.1 z.2.1 z.2.2.1 = 0 ∧
        regTangentialComplFun μ c lam_prev.2 z.2.2.1 z.2.2.2.1 z.2.2.2.2 = 0} := rfl
@[simp, grind =] theorem mem_regContactZeroSet_iff {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] {μ c : ℝ} {lam_prev : ℝ × E}
    {z : ℝ × ℝ × ℝ × E × E} : z ∈ regContactZeroSet μ c lam_prev ↔
      regNormalComplFun c lam_prev.1 z.1 z.2.1 z.2.2.1 = 0 ∧
        regTangentialComplFun μ c lam_prev.2 z.2.2.1 z.2.2.2.1 z.2.2.2.2 = 0 := Iff.rfl
/-- Exact Signorini–Coulomb contact zero set. -/
def exactContactZeroSet {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (μ : ℝ) : Set (ℝ × ℝ × ℝ × E × E) :=
  {z | IsNonpenetrating z.1 z.2.1 z.2.2.1 ∧ IsCoulombFriction μ z.2.2.1 z.2.2.2.1 z.2.2.2.2}
theorem exactContactZeroSet_def {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] (μ : ℝ) :
    exactContactZeroSet μ = {z : ℝ × ℝ × ℝ × E × E |
      IsNonpenetrating z.1 z.2.1 z.2.2.1 ∧ IsCoulombFriction μ z.2.2.1 z.2.2.2.1 z.2.2.2.2} := rfl
@[simp, grind =] theorem mem_exactContactZeroSet_iff {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] {μ : ℝ} {z : ℝ × ℝ × ℝ × E × E} :
    z ∈ exactContactZeroSet μ ↔
      IsNonpenetrating z.1 z.2.1 z.2.2.1 ∧ IsCoulombFriction μ z.2.2.1 z.2.2.2.1 z.2.2.2.2 :=
  Iff.rfl
private lemma exactContactZeroSet_subset_seqSetLiminf {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : ℝ} (hμ : 0 < μ)
    {cSeq : ℕ → ℝ} (hcSeq : Tendsto cSeq atTop atTop) (lam_prev : ℝ × E) :
    exactContactZeroSet μ ⊆
      TopologicalSpace.seqSetLiminf (fun m ↦ regContactZeroSet μ (cSeq m) lam_prev) := by
  rintro ⟨d_n, gVal, lam_n, lam_tau, v_tau⟩ ⟨hnp, hcoul⟩
  rw [TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto]
  have hinv : Tendsto (fun m ↦ (cSeq m)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hcSeq
  refine ⟨fun m ↦ (d_n + (lam_n - lam_prev.1) * (cSeq m)⁻¹, gVal, lam_n, lam_tau,
      v_tau + (cSeq m)⁻¹ • (lam_tau - lam_prev.2)), ?_, ?_⟩
  · have hd : Tendsto (fun m ↦ d_n + (lam_n - lam_prev.1) * (cSeq m)⁻¹) atTop (𝓝 d_n) := by
      simpa using (tendsto_const_nhds (x := d_n)).add
        ((tendsto_const_nhds (x := lam_n - lam_prev.1)).mul hinv)
    have hv : Tendsto (fun m ↦ v_tau + (cSeq m)⁻¹ • (lam_tau - lam_prev.2)) atTop (𝓝 v_tau) := by
      simpa using (tendsto_const_nhds (x := v_tau)).add
        (hinv.smul (tendsto_const_nhds (x := lam_tau - lam_prev.2)))
    exact hd.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds hv)))
  · filter_upwards [hcSeq.eventually (eventually_gt_atTop (0 : ℝ))] with m hm
    rw [mem_regContactZeroSet_iff, regNormalComplFun_eq_zero_iff,
      regTangentialComplFun_eq_zero_iff (frictionBound_nonneg hμ.le hnp.2.1)]
    have htr1 : trialNormalTraction (cSeq m) (d_n + (lam_n - lam_prev.1) * (cSeq m)⁻¹)
        gVal lam_prev.1 = trialNormalTraction (cSeq m) d_n gVal lam_n := by
      rw [trialNormalTraction_def, trialNormalTraction_def]; field_simp [hm.ne']; ring
    have htr2 : trialTangentialTraction (cSeq m) lam_prev.2
        (v_tau + (cSeq m)⁻¹ • (lam_tau - lam_prev.2)) =
        trialTangentialTraction (cSeq m) lam_tau v_tau := by
      rw [trialTangentialTraction_def, trialTangentialTraction_def, smul_add, smul_smul,
        mul_inv_cancel₀ hm.ne', one_smul]; abel
    exact ⟨htr1 ▸ (normalReturnMap_trial_fixedPoint_iff hm d_n gVal lam_n).mpr hnp,
      htr2 ▸ (tangentialReturnMap_trial_fixedPoint_iff hμ hm hnp.2.1 lam_tau v_tau).mpr hcoul⟩
private lemma seqSetLimsup_subset_exactContactZeroSet {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : ℝ} (hμ : 0 < μ)
    {cSeq : ℕ → ℝ} (hcSeq : Tendsto cSeq atTop atTop) (lam_prev : ℝ × E) :
    TopologicalSpace.seqSetLimsup (fun m ↦ regContactZeroSet μ (cSeq m) lam_prev) ⊆
      exactContactZeroSet μ := by
  rintro ⟨d_n, gVal, lam_n, lam_tau, v_tau⟩ hz
  rw [TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq] at hz
  obtain ⟨φ, u, hφ, hu, hmem⟩ := hz
  set c' : ℕ → ℝ := fun k ↦ cSeq (φ k)
  have hc' : Tendsto c' atTop atTop := hcSeq.comp hφ.tendsto_atTop
  have hc'_inv : Tendsto (fun k ↦ (c' k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hc'
  have hd_lim : Tendsto (fun k ↦ (u k).1) atTop (𝓝 d_n) :=
    continuous_fst.continuousAt.tendsto.comp hu
  have hg_lim : Tendsto (fun k ↦ (u k).2.1) atTop (𝓝 gVal) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hu
  have hln_lim : Tendsto (fun k ↦ (u k).2.2.1) atTop (𝓝 lam_n) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hu
  have hlt_lim : Tendsto (fun k ↦ (u k).2.2.2.1) atTop (𝓝 lam_tau) :=
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      continuous_snd))).continuousAt.tendsto.comp hu
  have hvt_lim : Tendsto (fun k ↦ (u k).2.2.2.2) atTop (𝓝 v_tau) :=
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      continuous_snd))).continuousAt.tendsto.comp hu
  have hn_rm : ∀ k, (u k).2.2.1 =
      normalReturnMap (trialNormalTraction (c' k) (u k).1 (u k).2.1 lam_prev.1) :=
    fun k ↦ (regNormalComplFun_eq_zero_iff _ _ _ _ _).mp (hmem k).1
  have hln_le : ∀ k, (u k).2.2.1 ≤ 0 := fun k ↦ hn_rm k ▸ normalReturnMap_nonpos _
  have hlam_n_nonpos : lam_n ≤ 0 := le_of_tendsto hln_lim (Eventually.of_forall hln_le)
  have hquot : Tendsto (fun k ↦ ((u k).2.2.1 - lam_prev.1) * (c' k)⁻¹) atTop (𝓝 0) := by
    simpa using (hln_lim.sub tendsto_const_nhds).mul hc'_inv
  have hgap_nonneg : 0 ≤ d_n - gVal := by
    refine le_of_tendsto_of_tendsto hquot (hd_lim.sub hg_lim) ?_
    filter_upwards [hc'.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
    have hmin : (u k).2.2.1 ≤ lam_prev.1 + c' k * ((u k).1 - (u k).2.1) := by
      rw [hn_rm k, normalReturnMap_eq_min_zero, trialNormalTraction_def]; exact min_le_left _ _
    calc ((u k).2.2.1 - lam_prev.1) * (c' k)⁻¹
      _ ≤ (c' k * ((u k).1 - (u k).2.1)) * (c' k)⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hk.le)
      _ = (u k).1 - (u k).2.1 := by rw [mul_comm (c' k), mul_assoc, mul_inv_cancel₀ hk.ne', mul_one]
  have hnp : IsNonpenetrating d_n gVal lam_n := by
    rw [isNonpenetrating_iff]; refine ⟨hgap_nonneg, hlam_n_nonpos, ?_⟩
    rcases eq_or_lt_of_le hlam_n_nonpos with rfl | hlam_neg
    · exact zero_mul _
    · have hgap_eq : d_n - gVal = 0 := by
        refine tendsto_nhds_unique (hd_lim.sub hg_lim) (hquot.congr' ?_)
        filter_upwards [hc'.eventually (eventually_gt_atTop (0 : ℝ)),
          hln_lim.eventually (Iio_mem_nhds hlam_neg)] with k hk hneg
        have htr_le : trialNormalTraction (c' k) (u k).1 (u k).2.1 lam_prev.1 ≤ 0 := by
          by_contra hp; rw [hn_rm k, normalReturnMap_of_pos (lt_of_not_ge hp)] at hneg
          exact lt_irrefl 0 hneg
        have heq := hn_rm k
        rw [normalReturnMap_of_nonpos htr_le, trialNormalTraction_def] at heq
        field_simp [hk.ne']; linarith
      rw [hgap_eq, mul_zero]
  have htau_rm : ∀ k, (u k).2.2.2.1 = tangentialReturnMap (frictionBound μ (u k).2.2.1)
      (trialTangentialTraction (c' k) lam_prev.2 (u k).2.2.2.2) := fun k ↦
    (regTangentialComplFun_eq_zero_iff (frictionBound_nonneg hμ.le (hln_le k))
      _ _ _ _).mp (hmem k).2
  have hcone : ‖lam_tau‖ ≤ -μ * lam_n := by
    refine le_of_tendsto_of_tendsto hlt_lim.norm ((tendsto_const_nhds (x := -μ)).mul hln_lim)
      (.of_forall fun k ↦ ?_)
    change ‖(u k).2.2.2.1‖ ≤ -μ * (u k).2.2.1; rw [htau_rm k]
    simpa [frictionBound_def] using
      norm_tangentialReturnMap_le (frictionBound_nonneg hμ.le (hln_le k)) _
  rw [mem_exactContactZeroSet_iff]; refine ⟨hnp, ?_⟩
  change IsCoulombFriction μ lam_n lam_tau v_tau; rw [isCoulombFriction_iff]
  refine ⟨fun h0 ↦ norm_le_zero_iff.mp (by nlinarith), fun hne ↦ ⟨hcone, ?_, ?_⟩⟩
  · intro hlt_strict
    have hdiff_lim : Tendsto (fun k ↦ frictionBound μ (u k).2.2.1 - ‖(u k).2.2.2.1‖) atTop
        (𝓝 (-μ * lam_n - ‖lam_tau‖)) := by
      simp_rw [frictionBound_def]
      exact ((tendsto_const_nhds (x := -μ)).mul hln_lim).sub hlt_lim.norm
    have hzero_lim : Tendsto (fun k ↦ (c' k)⁻¹ • ((u k).2.2.2.1 - lam_prev.2)) atTop (𝓝 0) := by
      simpa using hc'_inv.smul (hlt_lim.sub tendsto_const_nhds)
    refine tendsto_nhds_unique hvt_lim (hzero_lim.congr' ?_)
    filter_upwards [hc'.eventually (eventually_gt_atTop (0 : ℝ)),
      hdiff_lim.eventually (Ioi_mem_nhds (sub_pos.mpr hlt_strict))] with k hk hgap_pos
    have hlt_k : ‖(u k).2.2.2.1‖ < frictionBound μ (u k).2.2.1 := sub_pos.mp hgap_pos
    have hb_pos : 0 < frictionBound μ (u k).2.2.1 := (norm_nonneg _).trans_lt hlt_k
    have hv_le : ‖trialTangentialTraction (c' k) lam_prev.2 (u k).2.2.2.2‖ ≤
        frictionBound μ (u k).2.2.1 := by
      by_contra hgt; have hgt' := lt_of_not_ge hgt
      have hn : ‖(u k).2.2.2.1‖ = frictionBound μ (u k).2.2.1 := by
        rw [htau_rm k, tangentialReturnMap_of_lt_norm hgt', norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hb_pos (hb_pos.trans hgt')),
          div_mul_cancel₀ _ (hb_pos.trans hgt').ne']
      exact hlt_k.ne hn
    have heq := htau_rm k
    rw [tangentialReturnMap_of_norm_le hv_le, trialTangentialTraction_def] at heq
    have hsub : c' k • (u k).2.2.2.2 = (u k).2.2.2.1 - lam_prev.2 := by rw [heq]; abel
    rw [← hsub, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  · intro heq_cone
    have hlam_neg : lam_n < 0 := lt_of_le_of_ne hlam_n_nonpos hne
    set b := -μ * lam_n
    have hb : 0 < b := by change 0 < -μ * lam_n; nlinarith
    by_cases hv0 : v_tau = 0
    · exact ⟨0, le_rfl, by rw [hv0, zero_smul]⟩
    · have hv_pos : 0 < ‖v_tau‖ := norm_pos_iff.mpr hv0
      set w : ℕ → E := fun k ↦ (c' k)⁻¹ • lam_prev.2 + (u k).2.2.2.2
      have hw_lim : Tendsto w atTop (𝓝 v_tau) := by
        simpa [w] using (hc'_inv.smul (tendsto_const_nhds (x := lam_prev.2))).add hvt_lim
      have hbk_lim : Tendsto (fun k ↦ frictionBound μ (u k).2.2.1) atTop (𝓝 b) := by
        simp_rw [frictionBound_def]; exact (tendsto_const_nhds (x := -μ)).mul hln_lim
      have hprod_atTop := (hc'.atTop_mul_pos hv_pos hw_lim.norm).atTop_add hbk_lim.neg
      have hscale_lim := (hbk_lim.div hw_lim.norm hv_pos.ne').smul hw_lim
      have hcol : lam_tau = (b / ‖v_tau‖) • v_tau := by
        refine tendsto_nhds_unique hlt_lim (hscale_lim.congr' ?_)
        filter_upwards [hc'.eventually (eventually_gt_atTop (0 : ℝ)),
          hw_lim.norm.eventually (Ioi_mem_nhds hv_pos),
          hprod_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with k hk hwk hgt_sub
        have htr_eq : trialTangentialTraction (c' k) lam_prev.2 (u k).2.2.2.2 = c' k • w k := by
          simp only [w, trialTangentialTraction_def, smul_add, smul_smul,
            mul_inv_cancel₀ hk.ne', one_smul]
        have htr_norm : ‖c' k • w k‖ = c' k * ‖w k‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
        have hgt : frictionBound μ (u k).2.2.1 < ‖c' k • w k‖ := by
          rw [htr_norm]; linarith [show 0 < c' k * ‖w k‖ - frictionBound μ (u k).2.2.1 from hgt_sub]
        rw [htau_rm k, htr_eq, tangentialReturnMap_of_lt_norm hgt, htr_norm, smul_smul]
        congr 1; dsimp only [Pi.div_apply]; field_simp [hk.ne', hwk.ne']
      have hprod_one : ‖v_tau‖ / b * (b / ‖v_tau‖) = 1 := by field_simp [hb.ne', hv_pos.ne']
      exact ⟨‖v_tau‖ / b, div_nonneg hv_pos.le hb.le, by rw [hcol, smul_smul, hprod_one, one_smul]⟩
/-- **Repaired Theorem B (Kuratowski lower limit of regularized contact zero sets)**. -/
theorem seqSetLiminf_regContactZeroSet_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ} (hμ : 0 < μ) {cSeq : ℕ → ℝ} (hcSeq : Tendsto cSeq atTop atTop) (lam_prev : ℝ × E) :
    TopologicalSpace.seqSetLiminf (fun m ↦ regContactZeroSet μ (cSeq m) lam_prev) =
      exactContactZeroSet μ :=
  subset_antisymm ((TopologicalSpace.seqSetLiminf_subset_seqSetLimsup _).trans
    (seqSetLimsup_subset_exactContactZeroSet hμ hcSeq lam_prev))
    (exactContactZeroSet_subset_seqSetLiminf hμ hcSeq lam_prev)
/-- **Repaired Theorem B (Kuratowski upper limit of regularized contact zero sets)**. -/
theorem seqSetLimsup_regContactZeroSet_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ} (hμ : 0 < μ) {cSeq : ℕ → ℝ} (hcSeq : Tendsto cSeq atTop atTop) (lam_prev : ℝ × E) :
    TopologicalSpace.seqSetLimsup (fun m ↦ regContactZeroSet μ (cSeq m) lam_prev) =
      exactContactZeroSet μ :=
  subset_antisymm (seqSetLimsup_subset_exactContactZeroSet hμ hcSeq lam_prev)
    ((exactContactZeroSet_subset_seqSetLiminf hμ hcSeq lam_prev).trans
      (TopologicalSpace.seqSetLiminf_subset_seqSetLimsup _))
end AsymptoticAugmentationLimits

/-! ### 5. GNM-RM Stabilization, Local Quadratic Convergence, Kink Equality & Anti-Cycling -/
section GNMRMStabilization
/-- Coulomb cone feasibility of every non-converged `IsGNMRMStep` iterate ($\mu \ge 0$). -/
theorem IsGNMRMStep.cone_feasible_of_not_converged {R E Y : Type*}
    [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : WithLp 2 (R × WithLp 2 (ℝ × E)) → Y} {μ tol1 tol2 : ℝ}
    {x_curr x_next : WithLp 2 (R × WithLp 2 (ℝ × E))}
    (hstep : IsGNMRMStep F μ tol1 tol2 x_curr x_next) (hμ : 0 ≤ μ)
    (hnc : ¬ IsSolverConvergedAt F tol1 tol2 x_curr x_next) :
    (WithLp.ofLp (WithLp.ofLp x_next).2).1 ≤ 0 ∧
      ‖(WithLp.ofLp (WithLp.ofLp x_next).2).2‖ ≤ -μ * (WithLp.ofLp (WithLp.ofLp x_next).2).1 := by
  rcases (isGNMRMStep_iff F μ tol1 tol2 x_curr x_next).mp hstep with
    ⟨x_tr, _, ⟨hconv, rfl⟩ | ⟨_, _, hproj⟩⟩
  · exact absurd hconv hnc
  · rw [hproj]; exact ⟨contactReturnMap_fst_nonpos μ _, norm_contactReturnMap_snd_le hμ _⟩
/-- Exact-root fixed-point invariance of `IsGNMRMStep` for all tolerances. -/
theorem IsGNMRMStep.of_feasible_root {R E Y : Type*}
    [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : WithLp 2 (R × WithLp 2 (ℝ × E)) → Y} {μ : ℝ} (hμ : 0 ≤ μ) (tol1 tol2 : ℝ)
    {xStar : WithLp 2 (R × WithLp 2 (ℝ × E))} (hroot : F xStar = 0)
    (hne : (VariationalAnalysis.clarkeJacobian F xStar).Nonempty)
    (hn : (WithLp.ofLp (WithLp.ofLp xStar).2).1 ≤ 0)
    (htau : ‖(WithLp.ofLp (WithLp.ofLp xStar).2).2‖ ≤ -μ * (WithLp.ofLp (WithLp.ofLp xStar).2).1) :
    IsGNMRMStep F μ tol1 tol2 xStar xStar := by
  rw [isGNMRMStep_iff]; refine ⟨xStar, IsGNMStep.of_root hroot hne, ?_⟩
  by_cases hconv : IsSolverConvergedAt F tol1 tol2 xStar xStar
  · exact .inl ⟨hconv, rfl⟩
  · exact .inr ⟨hconv, rfl, ((contactReturnMap_eq_self_iff hμ _).mpr ⟨hn, htau⟩).symm⟩
/-- Full-state GNM-RM projection operator fixing $r$ and projecting $\lambda$. -/
def gnmrmProject {R E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] (μ : ℝ)
    (x : WithLp 2 (R × WithLp 2 (ℝ × E))) : WithLp 2 (R × WithLp 2 (ℝ × E)) :=
  WithLp.toLp 2 ((WithLp.ofLp x).1,
    WithLp.toLp 2 (contactReturnMap μ (WithLp.ofLp (WithLp.ofLp x).2)))
theorem gnmrmProject_def {R E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] (μ : ℝ)
    (x : WithLp 2 (R × WithLp 2 (ℝ × E))) : gnmrmProject μ x = WithLp.toLp 2 ((WithLp.ofLp x).1,
      WithLp.toLp 2 (contactReturnMap μ (WithLp.ofLp (WithLp.ofLp x).2))) := rfl
/-- Perturbation bound $\|\mathrm{gnmrmProject}_\mu(x) - x^*\| \le \sqrt{2(1 + \mu^2)}\|x - x^*\|$.
-/
theorem norm_gnmrmProject_sub_le_of_feasible {R E : Type*}
    [NormedAddCommGroup R] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : ℝ} (hμ : 0 ≤ μ) (x xStar : WithLp 2 (R × WithLp 2 (ℝ × E)))
    (hn : (WithLp.ofLp (WithLp.ofLp xStar).2).1 ≤ 0)
    (htau : ‖(WithLp.ofLp (WithLp.ofLp xStar).2).2‖ ≤ -μ * (WithLp.ofLp (WithLp.ofLp xStar).2).1) :
    ‖gnmrmProject μ x - xStar‖ ≤ Real.sqrt (2 * (1 + μ ^ 2)) * ‖x - xStar‖ := by
  have hfix : WithLp.toLp 2 (contactReturnMap μ (WithLp.ofLp (WithLp.ofLp xStar).2)) =
      (WithLp.ofLp xStar).2 := by rw [(contactReturnMap_eq_self_iff hμ _).mpr ⟨hn, htau⟩]
  have hlam := norm_contactReturnMap_sub_le_withLp hμ (WithLp.ofLp x).2 (WithLp.ofLp xStar).2
  rw [hfix] at hlam
  have hlhs : ‖gnmrmProject μ x - xStar‖ ^ 2 = ‖(WithLp.ofLp x).1 - (WithLp.ofLp xStar).1‖ ^ 2 +
      ‖WithLp.toLp 2 (contactReturnMap μ (WithLp.ofLp (WithLp.ofLp x).2)) -
        (WithLp.ofLp xStar).2‖ ^ 2 := by rw [gnmrmProject_def, WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hrhs : ‖x - xStar‖ ^ 2 = ‖(WithLp.ofLp x).1 - (WithLp.ofLp xStar).1‖ ^ 2 +
      ‖(WithLp.ofLp x).2 - (WithLp.ofLp xStar).2‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hsq : ‖gnmrmProject μ x - xStar‖ ^ 2 ≤
      (Real.sqrt (2 * (1 + μ ^ 2)) * ‖x - xStar‖) ^ 2 := by
    rw [hlhs, mul_pow, Real.sq_sqrt (by positivity), hrhs]
    have hlam_sq := pow_le_pow_left₀ (norm_nonneg _) hlam 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hlam_sq
    nlinarith [sq_nonneg ‖(WithLp.ofLp x).1 - (WithLp.ofLp xStar).1‖,
      sq_nonneg (μ * ‖(WithLp.ofLp x).1 - (WithLp.ofLp xStar).1‖)]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
/-- **Preservation of local Q-quadratic and Q-superlinear convergence** under GNM-RM. -/
theorem convergesQSuperlinearlyTo_of_gnmrm_quadratic_trial {R E Y : Type*}
    [NormedAddCommGroup R] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SeminormedAddCommGroup Y]
    {F : WithLp 2 (R × WithLp 2 (ℝ × E)) → Y} {μ tol1 tol2 M ρ : ℝ}
    {xStar : WithLp 2 (R × WithLp 2 (ℝ × E))} {x xTrial : ℕ → WithLp 2 (R × WithLp 2 (ℝ × E))}
    (hμ : 0 ≤ μ) (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hcontract : Real.sqrt (2 * (1 + μ ^ 2)) * M * ρ < 1)
    (hn : (WithLp.ofLp (WithLp.ofLp xStar).2).1 ≤ 0)
    (htau : ‖(WithLp.ofLp (WithLp.ofLp xStar).2).2‖ ≤ -μ * (WithLp.ofLp (WithLp.ofLp xStar).2).1)
    (hball0 : ‖x 0 - xStar‖ ≤ ρ)
    (hquad : ∀ k, ‖x k - xStar‖ ≤ ρ → ‖xTrial k - xStar‖ ≤ M * ‖x k - xStar‖ ^ 2)
    (hstep : ∀ k, IsSolverConvergedAt F tol1 tol2 (x k) (xTrial k) ∧ x (k + 1) = xTrial k ∨
      ¬ IsSolverConvergedAt F tol1 tol2 (x k) (xTrial k) ∧
        x (k + 1) = gnmrmProject μ (xTrial k)) :
    (∀ k, ‖x k - xStar‖ ≤ ρ) ∧
      (∀ k, ‖x (k + 1) - xStar‖ ≤ Real.sqrt (2 * (1 + μ ^ 2)) * M * ‖x k - xStar‖ ^ 2) ∧
      Optimization.ConvergesQSuperlinearlyTo x xStar := by
  set C := Real.sqrt (2 * (1 + μ ^ 2))
  have hC1 : 1 ≤ C := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg μ])
  have hC_nn : 0 ≤ C := by positivity
  have hone_step : ∀ k, ‖x k - xStar‖ ≤ ρ →
      ‖x (k + 1) - xStar‖ ≤ C * M * ‖x k - xStar‖ ^ 2 := fun k hk ↦ by
    rcases hstep k with ⟨_, hnext⟩ | ⟨_, hnext⟩
    · rw [hnext]; exact (hquad k hk).trans (by nlinarith [mul_nonneg hM (sq_nonneg ‖x k - xStar‖)])
    · rw [hnext]
      exact (norm_gnmrmProject_sub_le_of_feasible hμ (xTrial k) xStar hn htau).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hquad k hk) hC_nn)
  set q := C * M * ρ; have hq_nn : 0 ≤ q := by positivity
  have hall : ∀ k, ‖x k - xStar‖ ≤ ρ ∧ ‖x k - xStar‖ ≤ q ^ k * ‖x 0 - xStar‖ := by
    intro k; induction k with
    | zero => simp [hball0]
    | succ k ih =>
      have hsq := hone_step k ih.1
      have hsq_le : ‖x k - xStar‖ ^ 2 ≤ ρ * ‖x k - xStar‖ := by
        rw [sq]; exact mul_le_mul_of_nonneg_right ih.1 (norm_nonneg _)
      have hlin : ‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖ := by
        have h1 := mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hC_nn hM)
        linarith [show C * M * (ρ * ‖x k - xStar‖) = q * ‖x k - xStar‖ by ring]
      have hball_next : ‖x (k + 1) - xStar‖ ≤ ρ := by
        have hq_mul : q * ‖x k - xStar‖ ≤ q * ρ := mul_le_mul_of_nonneg_left ih.1 hq_nn
        nlinarith [norm_nonneg (x k - xStar)]
      refine ⟨hball_next, ?_⟩
      calc ‖x (k + 1) - xStar‖ ≤ q * (q ^ k * ‖x 0 - xStar‖) :=
            hlin.trans (mul_le_mul_of_nonneg_left ih.2 hq_nn)
        _ = q ^ (k + 1) * ‖x 0 - xStar‖ := by rw [pow_succ']; ring
  have hlim : Tendsto x atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hcontract).mul_const ‖x 0 - xStar‖
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hall k).2) (by simpa using hpow)
  refine ⟨fun k ↦ (hall k).1, fun k ↦ hone_step k (hall k).1,
    Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul_sq (C := C * M) hlim
      (.of_forall fun k ↦ ?_)⟩
  simpa [dist_eq_norm] using hone_step k (hall k).1
/-- **Clipped-stick kink equality**: `contactReturnMap` places `tangentialComplFun` at the kink. -/
theorem norm_contactReturnMap_snd_add_smul_eq_frictionBound {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {μ : ℝ} {lam_n_trial : ℝ} {lam_tau_trial : E}
    (hb : 0 < frictionBound μ (normalReturnMap lam_n_trial))
    (hgt : frictionBound μ (normalReturnMap lam_n_trial) < ‖lam_tau_trial‖) (c : ℝ) :
    let lam := contactReturnMap μ (lam_n_trial, lam_tau_trial)
    ‖lam.2 + c • (0 : E)‖ = frictionBound μ lam.1 ∧
      max (frictionBound μ lam.1) ‖lam.2 + c • (0 : E)‖ = frictionBound μ lam.1 := by
  intro lam
  have heq : ‖lam.2 + c • (0 : E)‖ = frictionBound μ lam.1 := by
    rw [smul_zero, add_zero]
    change ‖tangentialReturnMap (frictionBound μ (normalReturnMap lam_n_trial)) lam_tau_trial‖ =
      frictionBound μ (normalReturnMap lam_n_trial)
    rw [tangentialReturnMap_of_lt_norm hgt, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hb (hb.trans hgt)), div_mul_cancel₀ _ (hb.trans hgt).ne']
  exact ⟨heq, by rw [heq, max_self]⟩
/-- Coupled bulk-contact state space $\mathbb{R} \times (\mathbb{R} \times \mathbb{R}^1)$. -/
abbrev AntiCyclingSpace : Type := WithLp 2 (ℝ × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))
/-- Smooth nonlinear bulk residual $G(r, (\lambda_n, \lambda_\tau))$ on `AntiCyclingSpace`. -/
def antiCyclingBulkResidual (x : AntiCyclingSpace) : ℝ × EuclideanSpace ℝ (Fin 1) :=
  ((WithLp.ofLp x).1 - 1 + (WithLp.ofLp (WithLp.ofLp x).2).1 -
    2 * (WithLp.ofLp (WithLp.ofLp x).2).1 ^ 2, (WithLp.ofLp (WithLp.ofLp x).2).2)
theorem antiCyclingBulkResidual_def (x : AntiCyclingSpace) :
    antiCyclingBulkResidual x = ((WithLp.ofLp x).1 - 1 + (WithLp.ofLp (WithLp.ofLp x).2).1 -
      2 * (WithLp.ofLp (WithLp.ofLp x).2).1 ^ 2, (WithLp.ofLp (WithLp.ofLp x).2).2) := rfl
/-- Full coupled semismooth residual `fullSystemResidual` for `antiCyclingBulkResidual`. -/
def antiCyclingResidual (c : ℝ) (x : AntiCyclingSpace) :
    (ℝ × EuclideanSpace ℝ (Fin 1)) × ℝ × EuclideanSpace ℝ (Fin 1) :=
  fullSystemResidual antiCyclingBulkResidual (fun y ↦ (WithLp.ofLp y).1) (fun _ ↦ 0)
    (fun y ↦ (WithLp.ofLp (WithLp.ofLp y).2).1) (fun y ↦ (WithLp.ofLp (WithLp.ofLp y).2).2)
    (fun _ ↦ 0) 0 c x
theorem antiCyclingResidual_def (c : ℝ) (x : AntiCyclingSpace) :
    antiCyclingResidual c x = fullSystemResidual antiCyclingBulkResidual
      (fun y ↦ (WithLp.ofLp y).1) (fun _ ↦ 0) (fun y ↦ (WithLp.ofLp (WithLp.ofLp y).2).1)
      (fun y ↦ (WithLp.ofLp (WithLp.ofLp y).2).2) (fun _ ↦ 0) 0 c x := rfl
/-- Exact open-contact equilibrium $(1, 0, 0)$ of `antiCyclingResidual c`. -/
def antiCyclingRoot : AntiCyclingSpace := WithLp.toLp 2 (1, WithLp.toLp 2 (0, 0))
/-- Tensile trial state $p_0 = (0, 1, 0)$ visited by undamped GNM. -/
def antiCyclingP0 : AntiCyclingSpace := WithLp.toLp 2 (0, WithLp.toLp 2 (1, 0))
/-- Interpenetrating state $p_1 = (-1, 0, 0)$ visited by undamped GNM. -/
def antiCyclingP1 : AntiCyclingSpace := WithLp.toLp 2 (-1, WithLp.toLp 2 (0, 0))
/-- Feasible intermediate state $q_1 = (0, 0, 0)$ produced on step 1 of GNM-RM. -/
def antiCyclingQ1 : AntiCyclingSpace := WithLp.toLp 2 (0, WithLp.toLp 2 (0, 0))
private abbrev mkAC (r s t : ℝ) : AntiCyclingSpace :=
  WithLp.toLp 2 (r, WithLp.toLp 2 (s, EuclideanSpace.single 0 t))
private abbrev acR : AntiCyclingSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))).comp
    (WithLp.linearEquiv 2 ℝ (ℝ × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))).toContinuousLinearMap
private abbrev acSub : AntiCyclingSpace →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 1) :=
  (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 1))).toContinuousLinearMap.comp
    ((ContinuousLinearMap.snd ℝ ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))).comp
      (WithLp.linearEquiv 2 ℝ (ℝ × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))).toContinuousLinearMap)
private abbrev acLn : AntiCyclingSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1))).comp acSub
private abbrev acLt : AntiCyclingSpace →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1))).comp acSub
private lemma acR_apply (x : AntiCyclingSpace) : acR x = (WithLp.ofLp x).1 := rfl
@[simp] private lemma fst_root : WithLp.fst antiCyclingRoot = 1 := rfl
@[simp] private lemma snd_fst_root : (WithLp.snd antiCyclingRoot).fst = 0 := rfl
@[simp] private lemma snd_snd_root : (WithLp.snd antiCyclingRoot).snd = 0 := rfl
@[simp] private lemma fst_p0 : WithLp.fst antiCyclingP0 = 0 := rfl
@[simp] private lemma snd_fst_p0 : (WithLp.snd antiCyclingP0).fst = 1 := rfl
@[simp] private lemma snd_snd_p0 : (WithLp.snd antiCyclingP0).snd = 0 := rfl
@[simp] private lemma fst_p1 : WithLp.fst antiCyclingP1 = -1 := rfl
@[simp] private lemma snd_fst_p1 : (WithLp.snd antiCyclingP1).fst = 0 := rfl
@[simp] private lemma snd_snd_p1 : (WithLp.snd antiCyclingP1).snd = 0 := rfl
@[simp] private lemma fst_q1 : WithLp.fst antiCyclingQ1 = 0 := rfl
@[simp] private lemma snd_fst_q1 : (WithLp.snd antiCyclingQ1).fst = 0 := rfl
@[simp] private lemma snd_snd_q1 : (WithLp.snd antiCyclingQ1).snd = 0 := rfl
private lemma acLn_p0 : acLn antiCyclingP0 = 1 := rfl
private lemma acLn_p1 : acLn antiCyclingP1 = 0 := rfl
private lemma acLn_q1 : acLn antiCyclingQ1 = 0 := rfl
private lemma ac_ext {x y : AntiCyclingSpace} (hr : acR x = acR y) (hln : acLn x = acLn y)
    (hlt : acLt x = acLt y) : x = y := by
  rcases x with ⟨rx, ⟨sx, tx⟩⟩; rcases y with ⟨ry, ⟨sy, ty⟩⟩
  congr 1; exact Prod.ext hr (congrArg (WithLp.toLp 2) (Prod.ext hln hlt))
private lemma ctau_zero_mu (c : ℝ) (y : AntiCyclingSpace) :
    tangentialComplFun 0 c (acLn y) (acLt y) 0 = acLt y :=
  tangentialComplFun_of_frictionBound_eq_zero (by rw [frictionBound_def, neg_zero, zero_mul]) c _ 0
/-- For every $c > 0$, `antiCyclingRoot` $= (1, 0, 0)$ is the unique root of `antiCyclingResidual`.
-/
theorem antiCyclingResidual_eq_zero_iff {c : ℝ} (hc : 0 < c) (x : AntiCyclingSpace) :
    antiCyclingResidual c x = 0 ↔ x = antiCyclingRoot := by
  rw [antiCyclingResidual_def, fullSystemResidual_eq_zero_iff,
    normalComplFun_eq_zero_iff_isNonpenetrating hc,
    tangentialComplFun_of_frictionBound_eq_zero (by rw [frictionBound_def, neg_zero, zero_mul])]
  refine ⟨fun ⟨hG, hnp, hlt0⟩ ↦ ?_, ?_⟩
  · obtain ⟨hG1, _⟩ := Prod.ext_iff.mp hG
    obtain ⟨_, hln0, hcomp⟩ := (isNonpenetrating_iff _ _ _).mp hnp
    dsimp only [antiCyclingBulkResidual] at hG1; simp only [Prod.fst_zero] at hG1
    rw [sub_zero] at hcomp
    rcases eq_or_lt_of_le hln0 with h0 | hneg
    · exact ac_ext (by change x.ofLp.1 = 1; rw [h0] at hG1; linarith) h0 hlt0
    · have hr_eq : (WithLp.ofLp x).1 = 0 := (mul_eq_zero.mp hcomp).resolve_left hneg.ne
      rw [hr_eq] at hG1; exfalso; nlinarith [sq_nonneg (WithLp.ofLp (WithLp.ofLp x).2).1]
  · rintro rfl
    exact ⟨by simp [antiCyclingBulkResidual, antiCyclingRoot],
      (isNonpenetrating_iff _ _ _).mpr ⟨by simp [antiCyclingRoot],
        by simp [antiCyclingRoot], by simp [antiCyclingRoot]⟩, rfl⟩
private abbrev bulkDeriv (s : ℝ) : AntiCyclingSpace →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 1) :=
  (acR + (1 - 4 * s) • acLn).prod acLt
private lemma hasStrictFDerivAt_bulk (x : AntiCyclingSpace) :
    HasStrictFDerivAt antiCyclingBulkResidual (bulkDeriv (acLn x)) x := by
  have h1 := ((acR.hasStrictFDerivAt.sub (hasStrictFDerivAt_const (1 : ℝ) x)).add
    acLn.hasStrictFDerivAt).sub (((acLn.hasStrictFDerivAt.mul acLn.hasStrictFDerivAt).const_mul 2))
  have h2 : HasStrictFDerivAt _ (bulkDeriv (acLn x)) x :=
    (h1.prodMk acLt.hasStrictFDerivAt).congr_fderiv (by
      ext d; · change _ = acR d + (1 - 4 * acLn x) * acLn d; simp; ring
      · simp [bulkDeriv])
  exact h2.congr_of_eventuallyEq (.of_forall fun y ↦ by simp [antiCyclingBulkResidual, sq])
private lemma hasStrictFDerivAt_ctau (c : ℝ) (x : AntiCyclingSpace) :
    HasStrictFDerivAt (fun y ↦ tangentialComplFun 0 c (acLn y) (acLt y) 0) acLt x :=
  (acLt.hasStrictFDerivAt (x := x)).congr_of_eventuallyEq
    (.of_forall fun y ↦ (ctau_zero_mu c y).symm)
/-- At $p_0 = (0, 1, 0)$, `IsGNMStep` maps $p_0 \mapsto p_1 = (-1, 0, 0)$ uniquely. -/
theorem isGNMStep_antiCycling_p0_iff (c : ℝ) (x : AntiCyclingSpace) :
    IsGNMStep (antiCyclingResidual c) antiCyclingP0 x ↔ x = antiCyclingP1 := by
  let L₀ : AntiCyclingSpace →L[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin 1)) × ℝ × EuclideanSpace ℝ (Fin 1) :=
    (bulkDeriv 1).prod (acLn.prod acLt)
  have hCn : HasStrictFDerivAt (fun y ↦ normalComplFun c (acR y) 0 (acLn y)) acLn antiCyclingP0 :=
    acLn.hasStrictFDerivAt.congr_of_eventuallyEq (Filter.EventuallyEq.symm <| by
      filter_upwards [(isOpen_lt (-acLn - c • acR).continuous continuous_const).mem_nhds
        (by simp : (-acLn - c • acR) antiCyclingP0 < 0)] with y hy
      have hy' : -acLn y - c * acR y < 0 := by simpa using hy
      change normalComplFun c (acR y) 0 (acLn y) = acLn y
      rw [normalComplFun_def, sub_zero, max_eq_left hy'.le, add_zero])
  have hstrict : HasStrictFDerivAt (antiCyclingResidual c) L₀ antiCyclingP0 := by
    have hb := hasStrictFDerivAt_bulk antiCyclingP0; rw [acLn_p0] at hb
    exact hb.prodMk (hCn.prodMk (hasStrictFDerivAt_ctau c antiCyclingP0))
  have hFp0 : antiCyclingResidual c antiCyclingP0 = ((-2, 0), 1, 0) := by
    rw [antiCyclingResidual_def, fullSystemResidual_def]
    exact Prod.ext (by simp [antiCyclingBulkResidual, antiCyclingP0])
      (Prod.ext (by rw [normalComplFun_def]; simp [antiCyclingP0]) (ctau_zero_mu c antiCyclingP0))
  simp only [isGNMStep_iff, hstrict.clarkeJacobian_eq_singleton, mem_singleton_iff, exists_eq_left,
    hFp0]
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; ext <;> simp [L₀, bulkDeriv, map_sub]; norm_num⟩
  obtain ⟨hG, hRest⟩ := Prod.ext_iff.mp heq
  obtain ⟨hG1, hG2⟩ := Prod.ext_iff.mp hG; obtain ⟨hN, _⟩ := Prod.ext_iff.mp hRest
  simp only [L₀, bulkDeriv, ContinuousLinearMap.prod_apply, Prod.neg_mk, neg_neg] at hG1 hG2 hN
  have hln : acLn x = 0 := by have h1 := hN; rw [map_sub] at h1; simp at h1; simp; linarith
  have hlt : acLt x = 0 := by simpa [map_sub] using hG2
  have hr : acR x = -1 := by
    have h1 : acR (x - antiCyclingP0) + (1 - 4 * 1) * acLn (x - antiCyclingP0) = 2 := hG1
    rw [map_sub, map_sub, hln] at h1; simp at h1; simp; linarith
  exact ac_ext (by simpa using hr) (by simpa using hln) (by simpa using hlt)
/-- At $p_1 = (-1, 0, 0)$ ($c > 0$), `IsGNMStep` maps $p_1 \mapsto p_0 = (0, 1, 0)$ uniquely. -/
theorem isGNMStep_antiCycling_p1_iff {c : ℝ} (hc : 0 < c) (x : AntiCyclingSpace) :
    IsGNMStep (antiCyclingResidual c) antiCyclingP1 x ↔ x = antiCyclingP0 := by
  let L₁ : AntiCyclingSpace →L[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin 1)) × ℝ × EuclideanSpace ℝ (Fin 1) :=
    (bulkDeriv 0).prod ((-c • acR).prod acLt)
  have hCn : HasStrictFDerivAt (fun y ↦ normalComplFun c (acR y) 0 (acLn y))
      (-c • acR) antiCyclingP1 :=
    ((-c • acR).hasStrictFDerivAt).congr_of_eventuallyEq (Filter.EventuallyEq.symm <| by
      filter_upwards [(isOpen_lt continuous_const (-acLn - c • acR).continuous).mem_nhds
        (by simpa using hc : (0 : ℝ) < (-acLn - c • acR) antiCyclingP1)] with y hy
      have hy' : 0 < -acLn y - c * acR y := by simpa using hy
      change normalComplFun c (acR y) 0 (acLn y) = -c * acR y
      rw [normalComplFun_def, sub_zero, max_eq_right hy'.le]; ring)
  have hstrict : HasStrictFDerivAt (antiCyclingResidual c) L₁ antiCyclingP1 := by
    have hb := hasStrictFDerivAt_bulk antiCyclingP1; rw [acLn_p1] at hb
    exact hb.prodMk (hCn.prodMk (hasStrictFDerivAt_ctau c antiCyclingP1))
  have hFp1 : antiCyclingResidual c antiCyclingP1 = ((-2, 0), c, 0) := by
    rw [antiCyclingResidual_def, fullSystemResidual_def]
    exact Prod.ext (by simp [antiCyclingBulkResidual, antiCyclingP1]; norm_num)
      (Prod.ext (by rw [normalComplFun_def]; simp [antiCyclingP1, max_eq_right hc.le])
        (ctau_zero_mu c antiCyclingP1))
  simp only [isGNMStep_iff, hstrict.clarkeJacobian_eq_singleton, mem_singleton_iff, exists_eq_left,
    hFp1]
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; ext <;> simp [L₁, bulkDeriv, map_sub]; ring⟩
  obtain ⟨hG, hRest⟩ := Prod.ext_iff.mp heq
  obtain ⟨hG1, hG2⟩ := Prod.ext_iff.mp hG; obtain ⟨hN, _⟩ := Prod.ext_iff.mp hRest
  simp only [L₁, bulkDeriv, ContinuousLinearMap.prod_apply, Prod.neg_mk, neg_neg] at hG1 hG2 hN
  have hr : acR x = 0 := by
    have h1 : -c * acR (x - antiCyclingP1) = -c := hN
    rw [map_sub] at h1; simp at h1; simp; nlinarith
  have hlt : acLt x = 0 := by simpa [map_sub] using hG2
  have hln : acLn x = 1 := by
    have h1 : acR (x - antiCyclingP1) + (1 - 4 * 0) * acLn (x - antiCyclingP1) = 2 := hG1
    rw [map_sub, map_sub, hr] at h1; simp at h1; simp; linarith
  exact ac_ext (by simpa using hr) (by simpa using hln) (by simpa using hlt)
/-- **Undamped GNM Cycling Theorem**: undamped GNM from $p_1$ cycles with period $2$ forever. -/
theorem antiCycling_gnm_two_cycle {c : ℝ} (hc : 0 < c) {x : ℕ → AntiCyclingSpace}
    (hx0 : x 0 = antiCyclingP1)
    (hstep : ∀ k, IsGNMStep (antiCyclingResidual c) (x k) (x (k + 1))) :
    (∀ k, x (2 * k) = antiCyclingP1 ∧ x (2 * k + 1) = antiCyclingP0) ∧
      ¬ Tendsto x atTop (𝓝 antiCyclingRoot) := by
  have hcyc : ∀ k, x (2 * k) = antiCyclingP1 ∧ x (2 * k + 1) = antiCyclingP0 := by
    intro k; induction k with
    | zero => exact ⟨hx0, (isGNMStep_antiCycling_p1_iff hc (x 1)).mp (hx0 ▸ hstep 0)⟩
    | succ k ih =>
      have heven : x (2 * (k + 1)) = antiCyclingP1 := by
        simpa [Nat.mul_add] using (isGNMStep_antiCycling_p0_iff c _).mp (ih.2 ▸ hstep (2 * k + 1))
      exact ⟨heven, (isGNMStep_antiCycling_p1_iff hc _).mp (heven ▸ hstep (2 * (k + 1)))⟩
  refine ⟨hcyc, fun hlim ↦ ?_⟩
  have heq : antiCyclingP1 = antiCyclingRoot :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ ((hcyc k).1).symm)
      (hlim.comp (tendsto_atTop_mono (fun k : ℕ ↦ Nat.le_mul_of_pos_left k two_pos) tendsto_id))
  have hr := congrArg acR heq; simp at hr; norm_num at hr
private lemma tendsto_clm_prod {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : ℕ → E →L[ℝ] F} {B : ℕ → E →L[ℝ] G} {A₀ : E →L[ℝ] F} {B₀ : E →L[ℝ] G}
    (hA : Tendsto A atTop (𝓝 A₀)) (hB : Tendsto B atTop (𝓝 B₀)) :
    Tendsto (fun k ↦ (A k).prod (B k)) atTop (𝓝 (A₀.prod B₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hA hB ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (norm_nonneg (A k - A₀)) (norm_nonneg (B k - B₀))) fun v ↦ ?_)
    (by simpa using hA.add hB)
  change max ‖(A k - A₀) v‖ ‖(B k - B₀) v‖ ≤ (‖A k - A₀‖ + ‖B k - B₀‖) * ‖v‖
  rw [add_mul]; have hv := norm_nonneg v
  exact max_le
    (((A k - A₀).le_opNorm v).trans (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) hv)))
    (((B k - B₀).le_opNorm v).trans (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) hv)))
/-- **GNM-RM Anti-Cycling Stabilization Theorem**: GNM-RM reaches `antiCyclingRoot` in 2 steps. -/
theorem antiCycling_gnmrm_two_step_root {c tol1 tol2 : ℝ} (hc : 0 < c) (htol2 : tol2 ≤ 1) :
    (∀ q, IsGNMRMStep (antiCyclingResidual c) 0 tol1 tol2 antiCyclingP1 q ↔ q = antiCyclingQ1) ∧
      IsGNMRMStep (antiCyclingResidual c) 0 tol1 tol2 antiCyclingQ1 antiCyclingRoot := by
  refine ⟨fun q ↦ ?_, ?_⟩
  · rw [isGNMRMStep_iff]; simp_rw [isGNMStep_antiCycling_p1_iff hc]
    have hnc : ¬ IsSolverConvergedAt (antiCyclingResidual c) tol1 tol2 antiCyclingP1
        antiCyclingP0 := by
      intro hconv
      have hres := ((isSolverConvergedAt_iff _ _ _ _ _).mp hconv).2
      have hFp0 : antiCyclingResidual c antiCyclingP0 = ((-2, 0), 1, 0) := by
        rw [antiCyclingResidual_def, fullSystemResidual_def]
        exact Prod.ext (by simp [antiCyclingBulkResidual, antiCyclingP0])
          (Prod.ext (by rw [normalComplFun_def]; simp [antiCyclingP0])
            (ctau_zero_mu c antiCyclingP0))
      have hge1 := norm_fst_le (antiCyclingResidual c antiCyclingP0)
      have hge2 := norm_fst_le (antiCyclingResidual c antiCyclingP0).1
      rw [hFp0] at hres hge1 hge2
      have h2 : ‖(-2 : ℝ)‖ = 2 := by norm_num
      linarith
    simp only [exists_eq_left, hnc, false_and, not_false_eq_true, true_and, false_or]
    have hp0_pos : (0 : ℝ) < (WithLp.ofLp (WithLp.ofLp antiCyclingP0).2).1 := by
      simp [antiCyclingP0]
    have hproj : contactReturnMap 0 (WithLp.ofLp (WithLp.ofLp antiCyclingP0).2) = (0, 0) :=
      Prod.ext (by rw [contactReturnMap_fst]; exact normalReturnMap_of_pos hp0_pos)
        (by rw [contactReturnMap_snd, normalReturnMap_of_pos hp0_pos, frictionBound_zero_right,
          tangentialReturnMap_zero_bound])
    rw [hproj]
    refine ⟨fun ⟨hr, hlam⟩ ↦ ac_ext ?_ (congrArg Prod.fst hlam) (congrArg Prod.snd hlam),
      fun h ↦ by subst h; simp [antiCyclingP0, antiCyclingQ1]⟩
    rw [acR_apply]; simpa using hr
  · rw [isGNMRMStep_iff]
    let V_open : AntiCyclingSpace →L[ℝ]
        (ℝ × EuclideanSpace ℝ (Fin 1)) × ℝ × EuclideanSpace ℝ (Fin 1) :=
      (bulkDeriv 0).prod (acLn.prod acLt)
    have hV : V_open ∈
        VariationalAnalysis.clarkeJacobian (antiCyclingResidual c) antiCyclingQ1 := by
      refine VariationalAnalysis.bouligandJacobian_subset_clarkeJacobian _ _ ?_
      rw [VariationalAnalysis.mem_bouligandJacobian_iff]
      let d := mkAC 1 (-(c / 2)) 0
      let u : ℕ → AntiCyclingSpace := fun k ↦ antiCyclingQ1 + ((k : ℝ) + 1)⁻¹ • d
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have hu_lim : Tendsto u atTop (𝓝 antiCyclingQ1) := by
        simpa [u] using (tendsto_const_nhds (x := antiCyclingQ1)).add (hinv.smul_const d)
      have hfd : ∀ k : ℕ, HasFDerivAt (antiCyclingResidual c)
          ((bulkDeriv (acLn (u k))).prod (acLn.prod acLt)) (u k) := fun k ↦ by
        have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
        have hCn : HasFDerivAt (fun y ↦ normalComplFun c (acR y) 0 (acLn y)) acLn (u k) :=
          acLn.hasFDerivAt.congr_of_eventuallyEq (by
            filter_upwards [(isOpen_lt (-acLn - c • acR).continuous continuous_const).mem_nhds
              (by simp [u, d, map_add, map_smul]; nlinarith : (-acLn - c • acR) (u k) < 0)]
              with y hy
            have hy' : -acLn y - c * acR y < 0 := by simpa using hy
            change normalComplFun c (acR y) 0 (acLn y) = acLn y
            rw [normalComplFun_def, sub_zero, max_eq_left hy'.le, add_zero])
        exact (hasStrictFDerivAt_bulk (u k)).hasFDerivAt.prodMk
          (hCn.prodMk (hasStrictFDerivAt_ctau c (u k)).hasFDerivAt)
      refine ⟨u, hu_lim, fun k ↦ (hfd k).differentiableAt, ?_⟩
      simp_rw [fun k ↦ (hfd k).fderiv]
      refine tendsto_clm_prod ?_ tendsto_const_nhds
      have hln_lim : Tendsto (fun k ↦ acLn (u k)) atTop (𝓝 0) :=
        acLn_q1 ▸ (acLn.continuous.tendsto antiCyclingQ1 |>.comp hu_lim)
      let dCLM : AntiCyclingSpace →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 1) :=
        acLn.prod (0 : AntiCyclingSpace →L[ℝ] EuclideanSpace ℝ (Fin 1))
      let S := (ContinuousLinearMap.id ℝ ℝ).smulRight dCLM
      have hbd : (fun k : ℕ ↦ bulkDeriv (acLn (u k))) =
          fun k ↦ bulkDeriv 0 + S (-4 * acLn (u k)) := by
        ext k v; · simp [bulkDeriv, dCLM, S]; ring
        · simp [bulkDeriv, dCLM, S]
      rw [hbd]; simpa [S] using (tendsto_const_nhds (x := bulkDeriv 0)).add
        ((S.continuous.tendsto (-4 * 0)).comp (hln_lim.const_mul (-4)))
    have hgnm : IsGNMStep (antiCyclingResidual c) antiCyclingQ1 antiCyclingRoot := by
      rw [isGNMStep_iff]; refine ⟨V_open, hV, ?_⟩
      have hFq1 : antiCyclingResidual c antiCyclingQ1 = ((-1, 0), 0, 0) := by
        rw [antiCyclingResidual_def, fullSystemResidual_def]
        exact Prod.ext (by simp [antiCyclingBulkResidual, antiCyclingQ1])
          (Prod.ext (by rw [normalComplFun_def]; simp [antiCyclingQ1])
            (ctau_zero_mu c antiCyclingQ1))
      rw [hFq1]; ext <;> simp [V_open, bulkDeriv, map_sub]
    refine ⟨antiCyclingRoot, hgnm, ?_⟩
    by_cases hconv : IsSolverConvergedAt (antiCyclingResidual c) tol1 tol2 antiCyclingQ1
        antiCyclingRoot
    · exact .inl ⟨hconv, rfl⟩
    · exact .inr ⟨hconv, rfl, ((contactReturnMap_eq_self_iff le_rfl _).mpr
        ⟨by simp [antiCyclingRoot], by simp [antiCyclingRoot]⟩).symm⟩
end GNMRMStabilization
end Papers.arxiv_2508_11508
