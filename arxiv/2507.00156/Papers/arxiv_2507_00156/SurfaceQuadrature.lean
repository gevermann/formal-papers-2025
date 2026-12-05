module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Siebor and Svetlana Tlupova,
   "Localized evaluation and fast summation in the extrapolated regularization method for
   integrals in Stokes flow", arXiv:2507.00156 (v1), https://arxiv.org/abs/2507.00156v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Surface Quadrature via Spherical Coordinate-Chart Partition of Unity

This module formalizes the three-plane surface quadrature rule of Beale, Ying, and Wilson used in
the extrapolated regularization method of Siebor and Tlupova (`arXiv:2507.00156v1`) in Lean with
standard axioms. A closed smooth surface $\Gamma \subset \mathbb{R}^3$ is covered by overlapping
coordinate-plane projections $\Gamma_1, \Gamma_2, \Gamma_3$ defined by normal-cone apertures
$|\mathbf{n}(\mathbf{x}) \cdot \mathbf{e}_i| \ge \cos\theta$ (with standard choice
$\theta = 70^\circ$), weighted by an octahedral $C^\infty$ partition of unity
$\psi_1, \psi_2, \psi_3$ on the unit sphere $S^2$ together with the inverse Monge area factor
$|n_i(\mathbf{x})|^{-1} h^2$.

## Main declarations

* `quadBump`: smooth bump $b(r) = \exp(2r^2 / (r^2 - 1))$ for $|r| < 1$ and $0$ for $|r| \ge 1$.
* `quadBump_eq_exp_mul_expNegInvGlue`, `contDiff_quadBump`: algebraic bridge
  $b(r) = e^2 \cdot \mathrm{expNegInvGlue}((1 - r^2)/2)$ and $C^\infty$ smoothness on $\mathbb{R}$.
* `defaultApertureAngle`, `magicSphereAngle`: standard aperture $\theta = 70\pi / 180$ and sharp
  covering threshold $\theta_{\mathrm{crit}} = \arccos(1 / \sqrt{3})$.
* `coordBump`, `spherePartitionWeight`: coordinate-cone bump
  $\beta_i(\mathbf{n}) = b(\arccos|n_i| / \theta)$ and spherical partition weights
  $\psi_i(\mathbf{n}) = \beta_i(\mathbf{n}) / \sum_{j=1}^3 \beta_j(\mathbf{n})$.
* `sum_coordBump_pos`, `diagUnitVec`, `sum_coordBump_diagonal_eq_zero`,
  `forall_unit_sum_coordBump_pos_iff`: positivity of $\sum_{j=1}^3 \beta_j$ on $S^2$ for
  $\theta > \arccos(1/\sqrt{3})$ and sharpness at $(1/\sqrt{3}, 1/\sqrt{3}, 1/\sqrt{3})$.
* `inCoordPatch`, `surfaceQuadWeight`: patch membership $|n_i| \ge \cos\theta$ and weights
  $w_i(\mathbf{n}) = (\psi_i(\mathbf{n}) / |n_i|) h^2$ with zero-division guard, $C^\infty$
  smoothness on $S^2$, and area-Jacobian identity $\sum_{i=1}^3 w_i(\mathbf{n}) |n_i| = h^2$.
* `surfaceQuadratureSum`, `surfaceQuadratureLinearMap`,
  `surfaceQuadratureSum_filter_inCoordPatch_eq`: three-plane quadrature rule and patch-filtering
  invariance.
* `tendsto_sublinear_reg_div_spacing_atTop`: divergence $(c h^q) / h \to +\infty$ as $h \to 0^+$
  for $c > 0$ and $q < 1$.

## Source correspondence

* `\subsection{Quadrature}` (`\label{subsec:quadrature}`, lines 176–195 of `local_extrap_reg.tex`):
  `defaultApertureAngle`, `magicSphereAngle`, `inCoordPatch`, `quadBump`, `coordBump`,
  `spherePartitionWeight`, `tendsto_sublinear_reg_div_spacing_atTop`.
* Surface quadrature rule (`\label{quadrature}`, lines 180–184 of `local_extrap_reg.tex`):
  `surfaceQuadWeight`, `surfaceQuadratureSum`, `surfaceQuadratureLinearMap`,
  `surfaceQuadratureSum_filter_inCoordPatch_eq`, `sum_surfaceQuadWeight_mul_abs_normal_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Topology ContDiff

namespace Papers.arxiv_2507_00156

/-! ### Beale–Ying–Wilson smooth bump function -/

/-- The Beale–Ying–Wilson bump $b(r) = \exp(2 r^2 / (r^2 - 1))$ for $|r| < 1$ and $0$ otherwise. -/
def quadBump (r : ℝ) : ℝ :=
  if |r| < 1 then Real.exp (2 * r ^ 2 / (r ^ 2 - 1)) else 0
theorem quadBump_def (r : ℝ) :
    quadBump r = if |r| < 1 then Real.exp (2 * r ^ 2 / (r ^ 2 - 1)) else 0 := by rfl
theorem quadBump_of_abs_lt_one {r : ℝ} (hr : |r| < 1) :
    quadBump r = Real.exp (2 * r ^ 2 / (r ^ 2 - 1)) := by simp [quadBump, hr]
theorem quadBump_of_one_le_abs {r : ℝ} (hr : 1 ≤ |r|) : quadBump r = 0 := by
  simp [quadBump, not_lt.2 hr]

/-- Exact representation of `quadBump` via `expNegInvGlue`, exposing $C^\infty$ smoothness across
$|r| = 1$. -/
theorem quadBump_eq_exp_mul_expNegInvGlue (r : ℝ) :
    quadBump r = Real.exp 2 * expNegInvGlue ((1 - r ^ 2) / 2) := by
  rw [quadBump_def, expNegInvGlue]; split_ifs with h₁ h₂
  · exfalso; linarith [(sq_lt_one_iff_abs_lt_one r).2 h₁]
  · rw [← Real.exp_add]; congr 1
    have hsq : r ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one r).2 h₁
    have hne₁ : 1 - r ^ 2 ≠ 0 := by linarith
    have hne₂ : r ^ 2 - 1 ≠ 0 := by linarith
    field_simp; ring
  · rw [mul_zero]
  · exfalso; linarith [(one_le_sq_iff_one_le_abs r).2 (not_lt.1 h₁)]

/-- `quadBump` is $C^n$ for every $n \in \mathbb{N}_\infty$. -/
theorem contDiff_quadBump_enat {n : ℕ∞} : ContDiff ℝ n quadBump := by
  rw [show quadBump = fun r : ℝ ↦ Real.exp 2 * expNegInvGlue ((1 - r ^ 2) / 2) from
    funext quadBump_eq_exp_mul_expNegInvGlue]
  exact contDiff_const.mul
    (expNegInvGlue.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const 2))

/-- `quadBump` is $C^\infty$ on all of $\mathbb{R}$. -/
@[fun_prop] theorem contDiff_quadBump : ContDiff ℝ (⊤ : ℕ∞) quadBump := contDiff_quadBump_enat

/-- `quadBump` is differentiable everywhere on $\mathbb{R}$. -/
@[fun_prop] theorem differentiable_quadBump : Differentiable ℝ quadBump :=
  contDiff_quadBump.differentiable (by simp)

/-- `quadBump` is continuous on $\mathbb{R}$. -/
@[continuity, fun_prop] theorem continuous_quadBump : Continuous quadBump :=
  contDiff_quadBump.continuous

@[simp, grind =] theorem quadBump_zero : quadBump 0 = 1 := by simp [quadBump]
@[simp, grind =] theorem quadBump_one : quadBump 1 = 0 := by simp [quadBump]
/-- At $-1$, `quadBump` vanishes. -/
@[grind =] theorem quadBump_neg_one : quadBump (-1) = 0 := by simp [quadBump]
@[simp, grind =] theorem quadBump_neg (r : ℝ) : quadBump (-r) = quadBump r := by simp [quadBump]
@[simp, grind =] theorem quadBump_abs (r : ℝ) : quadBump |r| = quadBump r := by simp [quadBump]

/-- `quadBump` is everywhere nonnegative. -/
theorem quadBump_nonneg (r : ℝ) : 0 ≤ quadBump r := by
  rw [quadBump_def]; split_ifs
  · exact Real.exp_nonneg _
  · exact le_rfl

/-- `quadBump` is bounded above by $1$ everywhere on $\mathbb{R}$. -/
theorem quadBump_le_one (r : ℝ) : quadBump r ≤ 1 := by
  rw [quadBump_def]; split_ifs with hr
  · exact Real.exp_le_one_iff.2 (div_nonpos_of_nonneg_of_nonpos (by positivity)
      (by linarith [(sq_lt_one_iff_abs_lt_one r).2 hr]))
  · exact zero_le_one

/-- `quadBump r < 1` for every $r \ne 0$. -/
theorem quadBump_lt_one_of_ne_zero {r : ℝ} (hr : r ≠ 0) : quadBump r < 1 := by
  rw [quadBump_def]; split_ifs with h
  · exact Real.exp_lt_one_iff.2 (div_neg_of_pos_of_neg (by positivity)
      (by linarith [(sq_lt_one_iff_abs_lt_one r).2 h]))
  · exact zero_lt_one

@[simp, grind =] theorem quadBump_eq_one_iff {r : ℝ} : quadBump r = 1 ↔ r = 0 :=
  ⟨fun h ↦ by_contra fun hr ↦ (quadBump_lt_one_of_ne_zero hr).ne h, fun h ↦ h ▸ quadBump_zero⟩

@[simp, grind =] theorem quadBump_pos_iff {r : ℝ} : 0 < quadBump r ↔ |r| < 1 := by
  rw [quadBump_def]; split_ifs with hr <;> simp [hr, Real.exp_pos]

@[simp, grind =] theorem quadBump_eq_zero_iff {r : ℝ} : quadBump r = 0 ↔ 1 ≤ |r| := by
  rw [← not_lt]
  exact ⟨fun h hr ↦ (quadBump_pos_iff.2 hr).ne' h, fun h ↦ quadBump_of_one_le_abs (not_lt.1 h)⟩

/-- The open support of `quadBump` is $(-1, 1)$. -/
theorem support_quadBump : Function.support quadBump = Set.Ioo (-1) 1 := by
  ext r; simp only [Function.mem_support, Ne, quadBump_eq_zero_iff, not_le, abs_lt, Set.mem_Ioo]

/-- `quadBump` is strictly decreasing on $[0, 1]$. -/
theorem strictAntiOn_quadBump_Icc : StrictAntiOn quadBump (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy.2 with rfl | hy₁
  · rw [quadBump_one]; exact quadBump_pos_iff.2 (by rw [abs_of_nonneg hx.1]; exact hxy)
  · rw [quadBump_eq_exp_mul_expNegInvGlue, quadBump_eq_exp_mul_expNegInvGlue]
    apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
    have hxsq : x ^ 2 < y ^ 2 :=
      sq_lt_sq.2 (by rw [abs_of_nonneg hx.1, abs_of_nonneg hy.1]; exact hxy)
    have hpos_y : 0 < (1 - y ^ 2) / 2 := by nlinarith [hy.1, hy₁]
    have hlt_arg : (1 - y ^ 2) / 2 < (1 - x ^ 2) / 2 := by linarith
    have hpos_x : 0 < (1 - x ^ 2) / 2 := hpos_y.trans hlt_arg
    simp only [expNegInvGlue, not_le.2 hpos_y, not_le.2 hpos_x, ↓reduceIte, Real.exp_lt_exp,
      neg_lt_neg_iff]
    exact (inv_lt_inv₀ hpos_x hpos_y).2 hlt_arg

/-- `quadBump` is antitone on $[0, \infty)$. -/
theorem antitoneOn_quadBump_Ici : AntitoneOn quadBump (Set.Ici 0) := by
  intro x hx y _ hxy
  rw [quadBump_eq_exp_mul_expNegInvGlue, quadBump_eq_exp_mul_expNegInvGlue]
  exact mul_le_mul_of_nonneg_left
    (expNegInvGlue.monotone (by linarith [pow_le_pow_left₀ hx hxy 2])) (Real.exp_nonneg _)

/-! ### Aperture angles and spherical coordinate-chart partition of unity -/

/-- The standard patch aperture angle $\theta = 70^\circ = 70\pi / 180$. -/
def defaultApertureAngle : ℝ := 70 * Real.pi / 180
theorem defaultApertureAngle_def : defaultApertureAngle = 70 * Real.pi / 180 := by rfl
theorem defaultApertureAngle_eq : defaultApertureAngle = 7 * Real.pi / 18 := by
  rw [defaultApertureAngle_def]; ring

/-- The critical spherical covering angle $\theta_{\mathrm{crit}} = \arccos(1 / \sqrt{3})$. -/
def magicSphereAngle : ℝ := Real.arccos (1 / Real.sqrt 3)
theorem magicSphereAngle_def : magicSphereAngle = Real.arccos (1 / Real.sqrt 3) := by rfl

private theorem inv_sqrt_three_bounds :
    0 < 1 / Real.sqrt 3 ∧ 1 / 2 < 1 / Real.sqrt 3 ∧ 1 / Real.sqrt 3 < 1 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs3_gt_one : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3_lt_two : Real.sqrt 3 < 2 := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨by positivity, one_div_lt_one_div_of_lt hs3_pos hs3_lt_two,
    (div_lt_one hs3_pos).2 hs3_gt_one⟩

@[simp, grind =]
theorem cos_magicSphereAngle : Real.cos magicSphereAngle = 1 / Real.sqrt 3 := by
  obtain ⟨hpos, _, hlt⟩ := inv_sqrt_three_bounds
  rw [magicSphereAngle_def]; exact Real.cos_arccos (by linarith) hlt.le

theorem magicSphereAngle_pos : 0 < magicSphereAngle :=
  Real.arccos_pos.2 inv_sqrt_three_bounds.2.2

/-- The critical angle $\arccos(1/\sqrt{3})$ is strictly less than $\pi / 3 = 60^\circ$. -/
theorem magicSphereAngle_lt_pi_div_three : magicSphereAngle < Real.pi / 3 := by
  obtain ⟨_, hgt, hlt⟩ := inv_sqrt_three_bounds
  have hpi3 : Real.arccos (1 / 2) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three]; exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  rw [magicSphereAngle_def, ← hpi3]; exact Real.arccos_lt_arccos (by norm_num) hgt hlt.le

theorem pi_div_three_lt_defaultApertureAngle : Real.pi / 3 < defaultApertureAngle := by
  rw [defaultApertureAngle_def]; linarith [Real.pi_pos]

theorem defaultApertureAngle_lt_pi_div_two : defaultApertureAngle < Real.pi / 2 := by
  rw [defaultApertureAngle_def]; linarith [Real.pi_pos]

theorem defaultApertureAngle_pos : 0 < defaultApertureAngle :=
  (div_pos Real.pi_pos (by norm_num)).trans pi_div_three_lt_defaultApertureAngle

theorem magicSphereAngle_lt_defaultApertureAngle : magicSphereAngle < defaultApertureAngle :=
  magicSphereAngle_lt_pi_div_three.trans pi_div_three_lt_defaultApertureAngle

theorem cos_defaultApertureAngle_pos : 0 < Real.cos defaultApertureAngle :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [defaultApertureAngle_pos, Real.pi_pos], defaultApertureAngle_lt_pi_div_two⟩

/-- Every unit vector in $\mathbb{R}^3$ has a coordinate with $|n_j| \ge 1 / \sqrt{3}$. -/
theorem exists_abs_coord_ge_inv_sqrt_three {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    ∃ j : Fin 3, 1 / Real.sqrt 3 ≤ |n j| := by
  by_contra! h
  have hsum : ∑ j : Fin 3, (n j) ^ 2 = 1 := by
    have hsq := EuclideanSpace.real_norm_sq_eq n; rw [hn, one_pow] at hsq; exact hsq.symm
  have hlt : ∀ j : Fin 3, (n j) ^ 2 < 1 / 3 := fun j ↦ by
    have hsq := pow_lt_pow_left₀ (h j) (abs_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
  rw [Fin.sum_univ_three] at hsum; linarith [hlt 0, hlt 1, hlt 2]

/-- Coordinate-cone bump $\beta_i(\mathbf{n}) = b(\arccos|n_i| / \theta)$. -/
def coordBump (θ : ℝ) (i : Fin 3) (n : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  quadBump (Real.arccos |n i| / θ)
theorem coordBump_def (θ : ℝ) (i : Fin 3) (n : EuclideanSpace ℝ (Fin 3)) :
    coordBump θ i n = quadBump (Real.arccos |n i| / θ) := by rfl

/-- Normalized spherical partition weight $\psi_i(\mathbf{n}) = \beta_i / \sum_{j=1}^3 \beta_j$. -/
def spherePartitionWeight (θ : ℝ) (i : Fin 3) (n : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  coordBump θ i n / ∑ j : Fin 3, coordBump θ j n
theorem spherePartitionWeight_def (θ : ℝ) (i : Fin 3) (n : EuclideanSpace ℝ (Fin 3)) :
    spherePartitionWeight θ i n = coordBump θ i n / ∑ j : Fin 3, coordBump θ j n := by rfl

theorem coordBump_nonneg (θ : ℝ) (i : Fin 3) (n : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ coordBump θ i n := quadBump_nonneg _
theorem coordBump_le_one (θ : ℝ) (i : Fin 3) (n : EuclideanSpace ℝ (Fin 3)) :
    coordBump θ i n ≤ 1 := quadBump_le_one _

@[continuity, fun_prop] theorem continuous_coordBump (θ : ℝ) (i : Fin 3) :
    Continuous (coordBump θ i) :=
  continuous_quadBump.comp
    (((Real.continuous_arccos.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs)).div_const θ)

/-- Along polar inclination $|n_i| = \cos\alpha$ ($\alpha \in [-\pi/2, \pi/2]$, $\theta > 0$),
`coordBump` reduces to the smooth profile $b(\alpha / \theta)$. -/
theorem coordBump_polar_angle {θ : ℝ} (hθ : 0 < θ)
    {α : ℝ} (hα : α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    {i : Fin 3} {n : EuclideanSpace ℝ (Fin 3)} (hni : |n i| = Real.cos α) :
    coordBump θ i n = quadBump (α / θ) := by
  have hα_abs_le : |α| ≤ Real.pi := by linarith [abs_le.2 hα, Real.pi_pos]
  have hdiv : |α| / θ = |α / θ| := by rw [abs_div, abs_of_pos hθ]
  rw [coordBump_def, hni, ← Real.cos_abs α, Real.arccos_cos (abs_nonneg α) hα_abs_le, hdiv,
    quadBump_abs]

/-- For $0 < \theta \le \pi$, `coordBump θ i n = 0` whenever $|n_i| \le \cos\theta$. -/
theorem coordBump_eq_zero_of_abs_le_cos {θ : ℝ} (hθ₀ : 0 < θ) (hθπ : θ ≤ Real.pi)
    {i : Fin 3} {n : EuclideanSpace ℝ (Fin 3)} (h : |n i| ≤ Real.cos θ) :
    coordBump θ i n = 0 := by
  rw [coordBump_def, quadBump_eq_zero_iff]
  have harc : θ ≤ Real.arccos |n i| := by
    have := Real.antitone_arccos h; rwa [Real.arccos_cos hθ₀.le hθπ] at this
  exact ((one_le_div hθ₀).2 harc).trans (le_abs_self _)

/-- For $0 < \theta \le \pi$, `0 < coordBump θ i n` iff $\cos\theta < |n_i|$. -/
theorem coordBump_pos_iff {θ : ℝ} (hθ₀ : 0 < θ) (hθπ : θ ≤ Real.pi)
    {i : Fin 3} {n : EuclideanSpace ℝ (Fin 3)} :
    0 < coordBump θ i n ↔ Real.cos θ < |n i| := by
  refine ⟨fun hpos ↦ by_contra fun h ↦ ?_, fun hlt ↦ ?_⟩
  · linarith [coordBump_eq_zero_of_abs_le_cos hθ₀ hθπ (not_lt.1 h)]
  · rw [coordBump_def, quadBump_pos_iff, abs_of_nonneg (div_nonneg (Real.arccos_nonneg _) hθ₀.le),
      div_lt_one hθ₀]
    rcases le_or_gt |n i| 1 with hle1 | hgt1
    · rw [← Real.arccos_cos hθ₀.le hθπ]
      exact Real.arccos_lt_arccos (Real.neg_one_le_cos θ) hlt hle1
    · rwa [Real.arccos_of_one_le hgt1.le]

/-- Whenever $\theta > \arccos(1 / \sqrt{3})$, $\sum_{j=1}^3 \beta_j(\mathbf{n}) > 0$ on $S^2$. -/
theorem sum_coordBump_pos {θ : ℝ} (hθ : magicSphereAngle < θ)
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) : 0 < ∑ j : Fin 3, coordBump θ j n := by
  have hθ₀ : 0 < θ := magicSphereAngle_pos.trans hθ
  obtain ⟨j, hj⟩ := exists_abs_coord_ge_inv_sqrt_three hn
  have hj_pos : 0 < coordBump θ j n := by
    rw [coordBump_def, quadBump_pos_iff,
      abs_of_nonneg (div_nonneg (Real.arccos_nonneg _) hθ₀.le), div_lt_one hθ₀]
    exact (Real.antitone_arccos hj).trans_lt hθ
  exact Finset.sum_pos' (fun k _ ↦ coordBump_nonneg θ k n) ⟨j, Finset.mem_univ j, hj_pos⟩

theorem sum_coordBump_defaultApertureAngle_pos {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    0 < ∑ j : Fin 3, coordBump defaultApertureAngle j n :=
  sum_coordBump_pos magicSphereAngle_lt_defaultApertureAngle hn

/-- The positive body-diagonal unit vector $(1/\sqrt{3}, 1/\sqrt{3}, 1/\sqrt{3}) \in S^2$. -/
def diagUnitVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ ↦ 1 / Real.sqrt 3)
theorem diagUnitVec_def : diagUnitVec = WithLp.toLp 2 (fun _ ↦ 1 / Real.sqrt 3) := by rfl
@[simp, grind =] theorem diagUnitVec_apply (i : Fin 3) : diagUnitVec i = 1 / Real.sqrt 3 := by rfl

@[simp, grind =] theorem norm_diagUnitVec : ‖diagUnitVec‖ = 1 := by
  have hsq : ‖diagUnitVec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [diagUnitVec_apply, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  nlinarith [norm_nonneg diagUnitVec]

/-- For $0 < \theta \le \arccos(1 / \sqrt{3})$, every coordinate bump vanishes at `diagUnitVec`. -/
theorem coordBump_diagonal_eq_zero {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ magicSphereAngle)
    (j : Fin 3) : coordBump θ j diagUnitVec = 0 := by
  rw [coordBump_def, diagUnitVec_apply, abs_of_pos inv_sqrt_three_bounds.1, ← magicSphereAngle_def,
    quadBump_eq_zero_iff]
  exact ((one_le_div hθ₀).2 hθ).trans (le_abs_self _)

/-- Sharpness of `magicSphereAngle`: for $0 < \theta \le \arccos(1/\sqrt{3})$,
$\sum_{j=1}^3 \beta_j(\mathrm{diagUnitVec}) = 0$. -/
theorem sum_coordBump_diagonal_eq_zero {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ magicSphereAngle) :
    ∑ j : Fin 3, coordBump θ j diagUnitVec = 0 :=
  Finset.sum_eq_zero fun j _ ↦ coordBump_diagonal_eq_zero hθ₀ hθ j

/-- Exact criterion on $\theta > 0$ for $\sum_{j=1}^3 \beta_j(\mathbf{n}) > 0$ across $S^2$. -/
theorem forall_unit_sum_coordBump_pos_iff {θ : ℝ} (hθ₀ : 0 < θ) :
    (∀ n : EuclideanSpace ℝ (Fin 3), ‖n‖ = 1 → 0 < ∑ j : Fin 3, coordBump θ j n) ↔
      magicSphereAngle < θ := by
  refine ⟨fun hall ↦ by_contra fun h ↦ ?_, fun hθ _ hn ↦ sum_coordBump_pos hθ hn⟩
  have hpos := hall diagUnitVec norm_diagUnitVec
  rw [sum_coordBump_diagonal_eq_zero hθ₀ (not_lt.1 h)] at hpos; exact lt_irrefl 0 hpos

/-- Every spherical partition weight is nonnegative. -/
theorem spherePartitionWeight_nonneg (θ : ℝ) (i : Fin 3) (n : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ spherePartitionWeight θ i n :=
  div_nonneg (coordBump_nonneg θ i n) (Finset.sum_nonneg fun k _ ↦ coordBump_nonneg θ k n)

/-- Every spherical partition weight is bounded above by $1$. -/
theorem spherePartitionWeight_le_one (θ : ℝ) (i : Fin 3) (n : EuclideanSpace ℝ (Fin 3)) :
    spherePartitionWeight θ i n ≤ 1 := by
  rw [spherePartitionWeight_def]
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ coordBump_nonneg θ k n)
    with hzero | hpos
  · rw [← hzero, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).2
      (Finset.single_le_sum (fun k _ ↦ coordBump_nonneg θ k n) (Finset.mem_univ i))

/-- Partition-of-unity identity on $S^2$: for $\theta > \arccos(1 / \sqrt{3})$ and
$\|\mathbf{n}\| = 1$, $\sum_{i=1}^3 \psi_i(\mathbf{n}) = 1$. -/
theorem sum_spherePartitionWeight_eq_one {θ : ℝ} (hθ : magicSphereAngle < θ)
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    ∑ i : Fin 3, spherePartitionWeight θ i n = 1 := by
  simp_rw [spherePartitionWeight_def, ← Finset.sum_div]
  exact div_self (sum_coordBump_pos hθ hn).ne'

theorem sum_spherePartitionWeight_defaultApertureAngle_eq_one
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    ∑ i : Fin 3, spherePartitionWeight defaultApertureAngle i n = 1 :=
  sum_spherePartitionWeight_eq_one magicSphereAngle_lt_defaultApertureAngle hn

/-! ### Octahedral symmetries and axial evaluation -/

@[simp, grind =] theorem coordBump_neg (θ : ℝ) (i : Fin 3) (n : EuclideanSpace ℝ (Fin 3)) :
    coordBump θ i (-n) = coordBump θ i n := by simp [coordBump]

@[simp, grind =] theorem spherePartitionWeight_neg (θ : ℝ) (i : Fin 3)
    (n : EuclideanSpace ℝ (Fin 3)) :
    spherePartitionWeight θ i (-n) = spherePartitionWeight θ i n := by simp [spherePartitionWeight]

/-- Coordinate sign-flip invariance of `coordBump`. -/
theorem coordBump_sign_flip (θ : ℝ) (i : Fin 3) (s : Fin 3 → ℝ) (hs : ∀ k, |s k| = 1)
    (n : EuclideanSpace ℝ (Fin 3)) :
    coordBump θ i (WithLp.toLp 2 (fun k ↦ s k * n k)) = coordBump θ i n := by
  change quadBump (Real.arccos |s i * n i| / θ) = quadBump (Real.arccos |n i| / θ)
  rw [abs_mul, hs i, one_mul]

/-- Coordinate sign-flip invariance of `spherePartitionWeight`. -/
theorem spherePartitionWeight_sign_flip (θ : ℝ) (i : Fin 3) (s : Fin 3 → ℝ)
    (hs : ∀ k, |s k| = 1) (n : EuclideanSpace ℝ (Fin 3)) :
    spherePartitionWeight θ i (WithLp.toLp 2 (fun k ↦ s k * n k)) =
      spherePartitionWeight θ i n := by
  simp_rw [spherePartitionWeight_def, coordBump_sign_flip θ _ s hs n]

/-- Coordinate-permutation equivariance of `coordBump` under the octahedral action. -/
theorem coordBump_piLpCongrLeft (θ : ℝ) (σ : Equiv.Perm (Fin 3)) (i : Fin 3)
    (n : EuclideanSpace ℝ (Fin 3)) :
    coordBump θ (σ i) (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ n) = coordBump θ i n := by
  have happly : (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ n) (σ i) = n i := by
    simp [LinearIsometryEquiv.piLpCongrLeft_apply]
  rw [coordBump_def, coordBump_def, happly]

/-- Coordinate-permutation equivariance of `spherePartitionWeight` under the octahedral action. -/
theorem spherePartitionWeight_piLpCongrLeft (θ : ℝ) (σ : Equiv.Perm (Fin 3)) (i : Fin 3)
    (n : EuclideanSpace ℝ (Fin 3)) :
    spherePartitionWeight θ (σ i) (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ n) =
      spherePartitionWeight θ i n := by
  rw [spherePartitionWeight_def, coordBump_piLpCongrLeft, spherePartitionWeight_def]; congr 1
  rw [← Equiv.sum_comp σ (fun j ↦ coordBump θ j (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ n))]
  exact Finset.sum_congr rfl fun j _ ↦ coordBump_piLpCongrLeft θ σ j n

/-- For $0 < \theta \le \pi / 2$, `coordBump` at $\mathbf{e}_j$ equals $\delta_{ij}$. -/
theorem coordBump_single {θ : ℝ} (hθ₀ : 0 < θ) (hθ₂ : θ ≤ Real.pi / 2) (i j : Fin 3) :
    coordBump θ i (EuclideanSpace.single j (1 : ℝ)) = if i = j then 1 else 0 := by
  rw [coordBump_def, PiLp.single_apply]; split_ifs with hij
  · simp
  · rw [abs_zero, Real.arccos_zero, quadBump_eq_zero_iff]
    exact ((one_le_div hθ₀).2 hθ₂).trans (le_abs_self _)

/-- For $0 < \theta \le \pi / 2$, the $i$-th partition weight at $\mathbf{e}_j$ is $\delta_{ij}$. -/
theorem spherePartitionWeight_single {θ : ℝ} (hθ₀ : 0 < θ) (hθ₂ : θ ≤ Real.pi / 2)
    (i j : Fin 3) :
    spherePartitionWeight θ i (EuclideanSpace.single j (1 : ℝ)) = if i = j then 1 else 0 := by
  rw [spherePartitionWeight_def]; simp_rw [coordBump_single hθ₀ hθ₂]; simp

@[simp, grind =] theorem spherePartitionWeight_defaultApertureAngle_single (i j : Fin 3) :
    spherePartitionWeight defaultApertureAngle i (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then 1 else 0 :=
  spherePartitionWeight_single defaultApertureAngle_pos defaultApertureAngle_lt_pi_div_two.le i j

/-! ### Coordinate patches, quadrature weights, zero-division guard, and $C^\infty$ regularity -/

/-- Coordinate-patch membership $|\mathbf{n} \cdot \mathbf{e}_i| \ge \cos\theta$. -/
def inCoordPatch (θ : ℝ) (i : Fin 3) (n : EuclideanSpace ℝ (Fin 3)) : Prop := Real.cos θ ≤ |n i|

theorem inCoordPatch_def (θ : ℝ) (i : Fin 3) (n : EuclideanSpace ℝ (Fin 3)) :
    inCoordPatch θ i n ↔ Real.cos θ ≤ |n i| := by rfl

/-- Inner-product form $|\langle \mathbf{n}, \mathbf{e}_i \rangle| \ge \cos\theta$. -/
theorem inCoordPatch_iff_abs_inner_ge (θ : ℝ) (i : Fin 3) (n : EuclideanSpace ℝ (Fin 3)) :
    inCoordPatch θ i n ↔ Real.cos θ ≤ |inner ℝ n (EuclideanSpace.single i (1 : ℝ))| := by
  rw [inCoordPatch_def, EuclideanSpace.inner_single_right]; simp

@[simp, grind =] theorem inCoordPatch_neg (θ : ℝ) (i : Fin 3) (n : EuclideanSpace ℝ (Fin 3)) :
    inCoordPatch θ i (-n) ↔ inCoordPatch θ i n := by simp [inCoordPatch]

/-- For $\arccos(1 / \sqrt{3}) \le \theta \le \pi$, the three coordinate patches cover $S^2$. -/
theorem exists_inCoordPatch_of_norm_eq_one {θ : ℝ} (hθ₁ : magicSphereAngle ≤ θ) (hθπ : θ ≤ Real.pi)
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) : ∃ i : Fin 3, inCoordPatch θ i n := by
  obtain ⟨j, hj⟩ := exists_abs_coord_ge_inv_sqrt_three hn
  have hcos : Real.cos θ ≤ Real.cos magicSphereAngle :=
    Real.strictAntiOn_cos.antitoneOn ⟨magicSphereAngle_pos.le, hθ₁.trans hθπ⟩
      ⟨magicSphereAngle_pos.le.trans hθ₁, hθπ⟩ hθ₁
  rw [cos_magicSphereAngle] at hcos; exact ⟨j, hcos.trans hj⟩

/-- Surface quadrature weight $w_i(\mathbf{x}) = (\psi_i(\mathbf{n}(\mathbf{x})) / |n_i|) h^2$. -/
def surfaceQuadWeight (θ h : ℝ) (i : Fin 3) (n : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (spherePartitionWeight θ i n / |n i|) * h ^ 2
theorem surfaceQuadWeight_def (θ h : ℝ) (i : Fin 3) (n : EuclideanSpace ℝ (Fin 3)) :
    surfaceQuadWeight θ h i n = (spherePartitionWeight θ i n / |n i|) * h ^ 2 := by rfl

theorem surfaceQuadWeight_nonneg (θ h : ℝ) (i : Fin 3) (n : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ surfaceQuadWeight θ h i n :=
  mul_nonneg (div_nonneg (spherePartitionWeight_nonneg θ i n) (abs_nonneg _)) (sq_nonneg h)

@[simp, grind =] theorem surfaceQuadWeight_zero_spacing (θ : ℝ) (i : Fin 3)
    (n : EuclideanSpace ℝ (Fin 3)) : surfaceQuadWeight θ 0 i n = 0 := by simp [surfaceQuadWeight]
@[simp, grind =] theorem surfaceQuadWeight_neg_normal (θ h : ℝ) (i : Fin 3)
    (n : EuclideanSpace ℝ (Fin 3)) :
    surfaceQuadWeight θ h i (-n) = surfaceQuadWeight θ h i n := by simp [surfaceQuadWeight]
@[simp, grind =] theorem surfaceQuadWeight_neg_spacing (θ h : ℝ) (i : Fin 3)
    (n : EuclideanSpace ℝ (Fin 3)) :
    surfaceQuadWeight θ (-h) i n = surfaceQuadWeight θ h i n := by simp [surfaceQuadWeight]

/-- For $0 < \theta \le \pi$, `spherePartitionWeight θ i n = 0` whenever $|n_i| \le \cos\theta$. -/
theorem spherePartitionWeight_eq_zero_of_abs_le_cos {θ : ℝ} (hθ₀ : 0 < θ) (hθπ : θ ≤ Real.pi)
    {i : Fin 3} {n : EuclideanSpace ℝ (Fin 3)} (h : |n i| ≤ Real.cos θ) :
    spherePartitionWeight θ i n = 0 := by
  rw [spherePartitionWeight_def, coordBump_eq_zero_of_abs_le_cos hθ₀ hθπ h, zero_div]

/-- For $0 < \theta \le \pi$, `surfaceQuadWeight θ h i n = 0` whenever $|n_i| \le \cos\theta$. -/
theorem surfaceQuadWeight_eq_zero_of_abs_le_cos {θ h : ℝ} (hθ₀ : 0 < θ) (hθπ : θ ≤ Real.pi)
    {i : Fin 3} {n : EuclideanSpace ℝ (Fin 3)} (hni : |n i| ≤ Real.cos θ) :
    surfaceQuadWeight θ h i n = 0 := by
  rw [surfaceQuadWeight_def, spherePartitionWeight_eq_zero_of_abs_le_cos hθ₀ hθπ hni,
    zero_div, zero_mul]

/-- Any normal outside `inCoordPatch θ i` receives zero quadrature weight. -/
theorem surfaceQuadWeight_eq_zero_of_not_inCoordPatch {θ h : ℝ} (hθ₀ : 0 < θ) (hθπ : θ ≤ Real.pi)
    {i : Fin 3} {n : EuclideanSpace ℝ (Fin 3)} (hpatch : ¬ inCoordPatch θ i n) :
    surfaceQuadWeight θ h i n = 0 :=
  surfaceQuadWeight_eq_zero_of_abs_le_cos hθ₀ hθπ (not_le.1 hpatch).le

/-- Quadrature weights vanish on the patch boundary $|n_i| = \cos\theta$. -/
theorem surfaceQuadWeight_eq_zero_of_abs_eq_cos {θ h : ℝ} (hθ₀ : 0 < θ) (hθπ : θ ≤ Real.pi)
    {i : Fin 3} {n : EuclideanSpace ℝ (Fin 3)} (hbdry : |n i| = Real.cos θ) :
    surfaceQuadWeight θ h i n = 0 :=
  surfaceQuadWeight_eq_zero_of_abs_le_cos hθ₀ hθπ hbdry.le

/-- Zero-division guard: for $0 < \theta \le \pi$, `surfaceQuadWeight θ h i n ≠ 0` forces
$\cos\theta < |n_i|$. -/
theorem cos_lt_abs_of_surfaceQuadWeight_ne_zero {θ h : ℝ} (hθ₀ : 0 < θ) (hθπ : θ ≤ Real.pi)
    {i : Fin 3} {n : EuclideanSpace ℝ (Fin 3)} (hw : surfaceQuadWeight θ h i n ≠ 0) :
    Real.cos θ < |n i| :=
  by_contra fun h ↦ hw (surfaceQuadWeight_eq_zero_of_abs_le_cos hθ₀ hθπ (not_lt.1 h))

/-- Strict lower bound $|n_i| > \cos\theta > 0$ whenever $0 < \theta < \pi / 2$ and
`surfaceQuadWeight θ h i n ≠ 0`. -/
theorem pos_cos_and_lt_abs_of_surfaceQuadWeight_ne_zero {θ h : ℝ} (hθ₀ : 0 < θ)
    (hθ₂ : θ < Real.pi / 2) {i : Fin 3} {n : EuclideanSpace ℝ (Fin 3)}
    (hw : surfaceQuadWeight θ h i n ≠ 0) : 0 < Real.cos θ ∧ Real.cos θ < |n i| :=
  ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₂⟩,
    cos_lt_abs_of_surfaceQuadWeight_ne_zero hθ₀ (hθ₂.le.trans (by linarith [Real.pi_pos])) hw⟩

/-- Uniform upper bound $w_i(\mathbf{n}) \le h^2 / \cos\theta$ whenever $0 < \theta < \pi / 2$. -/
theorem surfaceQuadWeight_le_sq_div_cos {θ : ℝ} (hθ₀ : 0 < θ) (hθ₂ : θ < Real.pi / 2)
    (h : ℝ) (i : Fin 3) (n : EuclideanSpace ℝ (Fin 3)) :
    surfaceQuadWeight θ h i n ≤ h ^ 2 / Real.cos θ := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₂⟩
  rcases le_or_gt |n i| (Real.cos θ) with hle | hgt
  · rw [surfaceQuadWeight_eq_zero_of_abs_le_cos hθ₀ (hθ₂.le.trans (by linarith [Real.pi_pos])) hle]
    exact div_nonneg (sq_nonneg h) hcos.le
  · rw [surfaceQuadWeight_def, div_eq_mul_inv (h ^ 2), mul_comm (h ^ 2)]
    have hni : 0 < |n i| := hcos.trans hgt
    have hdiv : spherePartitionWeight θ i n / |n i| ≤ (Real.cos θ)⁻¹ :=
      (div_le_div_of_nonneg_right (spherePartitionWeight_le_one θ i n) hni.le).trans
        ((one_div_le_one_div_of_le hcos hgt.le).trans_eq (one_div _))
    exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg h)

/-- At $\mathbf{e}_j$ and $0 < \theta \le \pi / 2$, the $i$-th weight is $h^2 \delta_{ij}$. -/
theorem surfaceQuadWeight_single {θ : ℝ} (hθ₀ : 0 < θ) (hθ₂ : θ ≤ Real.pi / 2)
    (h : ℝ) (i j : Fin 3) :
    surfaceQuadWeight θ h i (EuclideanSpace.single j (1 : ℝ)) = if i = j then h ^ 2 else 0 := by
  rw [surfaceQuadWeight_def, spherePartitionWeight_single hθ₀ hθ₂, PiLp.single_apply]
  split_ifs with hij <;> simp

private theorem abs_coord_lt_cos_mem_nhds {θ : ℝ} (hcos : 0 < Real.cos θ) {i : Fin 3}
    {n : EuclideanSpace ℝ (Fin 3)} (hni : n i = 0) :
    {x : EuclideanSpace ℝ (Fin 3) | |x i| < Real.cos θ} ∈ 𝓝 n :=
  (isOpen_gt' (Real.cos θ)).preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs |>.mem_nhds
    (by simp [hni, hcos])

private theorem contDiffAt_abs_coord {i : Fin 3} {n : EuclideanSpace ℝ (Fin 3)} (hni : n i ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 3) ↦ |x i|) n := by
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  rcases lt_or_gt_of_ne hni with hneg | hpos
  · refine ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.neg).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_gt' (0 : ℝ)).preimage hproj |>.mem_nhds hneg] with x hx
    exact abs_of_neg hx
  · refine (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt' (0 : ℝ)).preimage hproj |>.mem_nhds hpos] with x hx
    exact abs_of_pos hx

private theorem contDiffAt_coordBump_of_abs_lt_one {θ : ℝ} (hθ₀ : 0 < θ) (hθ₂ : θ < Real.pi / 2)
    {i : Fin 3} {n : EuclideanSpace ℝ (Fin 3)} (hn : |n i| < 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (coordBump θ i) n := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₂⟩
  have hθπ : θ ≤ Real.pi := hθ₂.le.trans (by linarith [Real.pi_pos])
  by_cases hni : n i = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [abs_coord_lt_cos_mem_nhds hcos hni] with x hx
    exact coordBump_eq_zero_of_abs_le_cos hθ₀ hθπ hx.le
  · have harc : ContDiffAt ℝ (⊤ : ℕ∞) Real.arccos |n i| :=
      Real.contDiffAt_arccos (by linarith [abs_nonneg (n i)]) hn.ne
    change ContDiffAt ℝ (⊤ : ℕ∞)
      ((fun r ↦ quadBump (r / θ)) ∘ Real.arccos ∘ fun x : EuclideanSpace ℝ (Fin 3) ↦ |x i|) n
    exact (contDiff_quadBump.comp (contDiff_id.div_const θ)).contDiffAt.comp n
      (harc.comp n (contDiffAt_abs_coord hni))

private theorem coord_eq_zero_of_norm_eq_one_of_abs_eq_one
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) {m j : Fin 3}
    (hm : |n m| = 1) (hj : j ≠ m) : n j = 0 := by
  have hsum : ∑ k : Fin 3, (n k) ^ 2 = 1 := by
    have hsq := EuclideanSpace.real_norm_sq_eq n; rw [hn, one_pow] at hsq; exact hsq.symm
  have hm_sq : (n m) ^ 2 = 1 := by rw [← sq_abs, hm, one_pow]
  have herase : ∑ k ∈ Finset.univ.erase m, (n k) ^ 2 = 0 := by
    linarith [Finset.add_sum_erase Finset.univ (fun k ↦ (n k) ^ 2) (Finset.mem_univ m)]
  exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (n k)).1 herase j
    (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩))

/-- $C^\infty$ smoothness of `spherePartitionWeight θ i` at every unit vector $\mathbf{n} \in S^2$
when $\arccos(1 / \sqrt{3}) < \theta < \pi / 2$. Near $|n_m| = 1$, $\beta_j \equiv 0$ for $j \ne m$,
so $\psi_i$ is locally constant ($\delta_{im}$). -/
theorem contDiffAt_spherePartitionWeight {θ : ℝ}
    (hθ₁ : magicSphereAngle < θ) (hθ₂ : θ < Real.pi / 2)
    (i : Fin 3) {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (spherePartitionWeight θ i) n := by
  have hθ₀ : 0 < θ := magicSphereAngle_pos.trans hθ₁
  have hθπ : θ ≤ Real.pi := hθ₂.le.trans (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₂⟩
  have hcos_lt_one : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ₀.le, hθπ⟩ hθ₀
  by_cases hall : ∀ m : Fin 3, |n m| < 1
  · exact (contDiffAt_coordBump_of_abs_lt_one hθ₀ hθ₂ (hall i)).div
      (ContDiffAt.sum fun j _ ↦ contDiffAt_coordBump_of_abs_lt_one hθ₀ hθ₂ (hall j))
      (sum_coordBump_pos hθ₁ hn).ne'
  · push Not at hall; obtain ⟨m, hm_ge⟩ := hall
    have hm_eq : |n m| = 1 :=
      le_antisymm (by simpa [Real.norm_eq_abs, hn] using PiLp.norm_apply_le n m) hm_ge
    have hU_m : {x : EuclideanSpace ℝ (Fin 3) | Real.cos θ < |x m|} ∈ 𝓝 n :=
      (isOpen_lt' (Real.cos θ)).preimage (EuclideanSpace.proj (𝕜 := ℝ) m).continuous.abs |>.mem_nhds
        (by change Real.cos θ < |n m|; linarith)
    have hU_all : (⋂ j ∈ Finset.univ.erase m,
        {x : EuclideanSpace ℝ (Fin 3) | |x j| < Real.cos θ}) ∈ 𝓝 n :=
      (Filter.biInter_finset_mem (Finset.univ.erase m)).2 fun j hj ↦
        abs_coord_lt_cos_mem_nhds hcos_pos
          (coord_eq_zero_of_norm_eq_one_of_abs_eq_one hn hm_eq (Finset.mem_erase.1 hj).1)
    refine (contDiffAt_const (c := if i = m then (1 : ℝ) else 0)).congr_of_eventuallyEq ?_
    filter_upwards [hU_m, hU_all] with x hxm hxother
    have hbm_pos : 0 < coordBump θ m x := (coordBump_pos_iff hθ₀ hθπ).2 hxm
    have hb_zero : ∀ j : Fin 3, j ≠ m → coordBump θ j x = 0 := fun j hj ↦
      coordBump_eq_zero_of_abs_le_cos hθ₀ hθπ
        (Set.mem_iInter₂.1 hxother j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)).le
    rw [spherePartitionWeight_def, Finset.sum_eq_single m (fun j _ hj ↦ hb_zero j hj)
      (fun hnot ↦ absurd (Finset.mem_univ m) hnot)]
    split_ifs with him
    · subst him; exact div_self hbm_pos.ne'
    · rw [hb_zero i him, zero_div]

/-- `spherePartitionWeight θ i` is $C^\infty$ on $S^2$ for
$\arccos(1 / \sqrt{3}) < \theta < \pi / 2$. -/
theorem contDiffOn_spherePartitionWeight_sphere {θ : ℝ}
    (hθ₁ : magicSphereAngle < θ) (hθ₂ : θ < Real.pi / 2) (i : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (spherePartitionWeight θ i) (Metric.sphere 0 1) :=
  fun _ hn ↦ (contDiffAt_spherePartitionWeight hθ₁ hθ₂ i
    (mem_sphere_zero_iff_norm.1 hn)).contDiffWithinAt

/-- `spherePartitionWeight θ i` is continuous on $S^2$ whenever $\theta > \arccos(1 / \sqrt{3})$. -/
theorem continuousOn_spherePartitionWeight_sphere {θ : ℝ}
    (hθ₁ : magicSphereAngle < θ) (i : Fin 3) :
    ContinuousOn (spherePartitionWeight θ i) (Metric.sphere 0 1) :=
  (continuous_coordBump θ i).continuousOn.div
    (by fun_prop : Continuous fun x ↦ ∑ j : Fin 3, coordBump θ j x).continuousOn
    fun _ hn ↦ (sum_coordBump_pos hθ₁ (mem_sphere_zero_iff_norm.1 hn)).ne'

/-- $C^\infty$ smoothness of `surfaceQuadWeight θ h i` at every unit vector $\mathbf{n} \in S^2$
whenever $\arccos(1 / \sqrt{3}) < \theta < \pi / 2$. -/
theorem contDiffAt_surfaceQuadWeight {θ : ℝ}
    (hθ₁ : magicSphereAngle < θ) (hθ₂ : θ < Real.pi / 2)
    (h : ℝ) (i : Fin 3) {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (surfaceQuadWeight θ h i) n := by
  have hθ₀ : 0 < θ := magicSphereAngle_pos.trans hθ₁
  have hθπ : θ ≤ Real.pi := hθ₂.le.trans (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₂⟩
  by_cases hni : n i = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [abs_coord_lt_cos_mem_nhds hcos_pos hni] with x hx
    exact surfaceQuadWeight_eq_zero_of_abs_le_cos hθ₀ hθπ hx.le
  · exact ((contDiffAt_spherePartitionWeight hθ₁ hθ₂ i hn).div
      (contDiffAt_abs_coord hni) (abs_ne_zero.2 hni)).mul contDiffAt_const

/-- `surfaceQuadWeight θ h i` is $C^\infty$ on $S^2$ for
$\arccos(1 / \sqrt{3}) < \theta < \pi / 2$. -/
theorem contDiffOn_surfaceQuadWeight_sphere {θ : ℝ}
    (hθ₁ : magicSphereAngle < θ) (hθ₂ : θ < Real.pi / 2) (h : ℝ) (i : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (surfaceQuadWeight θ h i) (Metric.sphere 0 1) :=
  fun _ hn ↦ (contDiffAt_surfaceQuadWeight hθ₁ hθ₂ h i
    (mem_sphere_zero_iff_norm.1 hn)).contDiffWithinAt

/-- `surfaceQuadWeight θ h i` is continuous on $S^2$ for
$\arccos(1 / \sqrt{3}) < \theta < \pi / 2$. -/
theorem continuousOn_surfaceQuadWeight_sphere {θ : ℝ}
    (hθ₁ : magicSphereAngle < θ) (hθ₂ : θ < Real.pi / 2) (h : ℝ) (i : Fin 3) :
    ContinuousOn (surfaceQuadWeight θ h i) (Metric.sphere 0 1) :=
  (contDiffOn_surfaceQuadWeight_sphere hθ₁ hθ₂ h i).continuousOn

/-! ### Area-Jacobian identity and three-plane surface quadrature rule -/

/-- Area-Jacobian cancellation identity: for $\arccos(1 / \sqrt{3}) < \theta \le \pi / 2$ and any
unit normal $\mathbf{n} \in S^2$, $\sum_{i=1}^3 w_i(\mathbf{n}) |n_i| = h^2$. -/
theorem sum_surfaceQuadWeight_mul_abs_eq {θ : ℝ}
    (hθ₁ : magicSphereAngle < θ) (hθ₂ : θ ≤ Real.pi / 2)
    (h : ℝ) {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    ∑ i : Fin 3, surfaceQuadWeight θ h i n * |n i| = h ^ 2 := by
  have hθ₀ : 0 < θ := magicSphereAngle_pos.trans hθ₁
  have hθπ : θ ≤ Real.pi := hθ₂.trans (by linarith [Real.pi_pos])
  have hcos_nonneg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ₂⟩
  have hterm : ∀ i : Fin 3,
      surfaceQuadWeight θ h i n * |n i| = spherePartitionWeight θ i n * h ^ 2 := fun i ↦ by
    by_cases hni : n i = 0
    · have habs : |n i| ≤ Real.cos θ := by simpa [hni] using hcos_nonneg
      rw [hni, abs_zero, mul_zero,
        spherePartitionWeight_eq_zero_of_abs_le_cos hθ₀ hθπ habs, zero_mul]
    · rw [surfaceQuadWeight_def]; have habs : |n i| ≠ 0 := abs_ne_zero.2 hni; field_simp [habs]
  simp_rw [hterm, ← Finset.sum_mul, sum_spherePartitionWeight_eq_one hθ₁ hn, one_mul]

/-- Pointwise area-Jacobian identity at any point with unit normal $\|\mathbf{n}(x)\| = 1$. -/
theorem sum_surfaceQuadWeight_mul_abs_normal_eq {θ : ℝ}
    (hθ₁ : magicSphereAngle < θ) (hθ₂ : θ ≤ Real.pi / 2) (h : ℝ)
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (hn : ‖n x‖ = 1) :
    ∑ i : Fin 3, surfaceQuadWeight θ h i (n x) * |n x i| = h ^ 2 :=
  sum_surfaceQuadWeight_mul_abs_eq hθ₁ hθ₂ h hn

theorem sum_surfaceQuadWeight_defaultApertureAngle_mul_abs_normal_eq (h : ℝ)
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (hn : ‖n x‖ = 1) :
    ∑ i : Fin 3, surfaceQuadWeight defaultApertureAngle h i (n x) * |n x i| = h ^ 2 :=
  sum_surfaceQuadWeight_mul_abs_normal_eq magicSphereAngle_lt_defaultApertureAngle
    defaultApertureAngle_lt_pi_div_two.le h n x hn

/-- The Beale–Ying–Wilson three-plane surface quadrature sum
$\sum_{i=1}^3 \sum_{\mathbf{x} \in \Gamma_i} w_i(\mathbf{x}) f(\mathbf{x})$. -/
def surfaceQuadratureSum {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (θ h : ℝ) (Γ : Fin 3 → Finset (EuclideanSpace ℝ (Fin 3)))
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → V) : V :=
  ∑ i : Fin 3, ∑ x ∈ Γ i, surfaceQuadWeight θ h i (n x) • f x

section QuadratureProperties

variable {V : Type*} [AddCommMonoid V] [Module ℝ V] (θ h : ℝ)
  (Γ : Fin 3 → Finset (EuclideanSpace ℝ (Fin 3)))
  (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))

theorem surfaceQuadratureSum_def (f : EuclideanSpace ℝ (Fin 3) → V) :
    surfaceQuadratureSum θ h Γ n f =
      ∑ i : Fin 3, ∑ x ∈ Γ i, surfaceQuadWeight θ h i (n x) • f x := by rfl

@[simp, grind =] theorem surfaceQuadratureSum_zero :
    surfaceQuadratureSum θ h Γ n (0 : EuclideanSpace ℝ (Fin 3) → V) = 0 := by
  simp [surfaceQuadratureSum]

theorem surfaceQuadratureSum_add (f g : EuclideanSpace ℝ (Fin 3) → V) :
    surfaceQuadratureSum θ h Γ n (f + g) =
      surfaceQuadratureSum θ h Γ n f + surfaceQuadratureSum θ h Γ n g := by
  simp [surfaceQuadratureSum, smul_add, Finset.sum_add_distrib]

theorem surfaceQuadratureSum_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin 3) → V) :
    surfaceQuadratureSum θ h Γ n (c • f) = c • surfaceQuadratureSum θ h Γ n f := by
  simp only [surfaceQuadratureSum, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ smul_comm _ _ _

/-- `surfaceQuadratureSum` bundled as an $\mathbb{R}$-linear functional. -/
def surfaceQuadratureLinearMap : (EuclideanSpace ℝ (Fin 3) → V) →ₗ[ℝ] V where
  toFun := surfaceQuadratureSum θ h Γ n
  map_add' := surfaceQuadratureSum_add θ h Γ n
  map_smul' c f := by simpa using surfaceQuadratureSum_smul θ h Γ n c f

@[simp, grind =] theorem surfaceQuadratureLinearMap_apply (f : EuclideanSpace ℝ (Fin 3) → V) :
    surfaceQuadratureLinearMap θ h Γ n f = surfaceQuadratureSum θ h Γ n f := by rfl

/-- Scalar form $\sum_{i=1}^3 \sum_{\mathbf{x} \in \Gamma_i} f(\mathbf{x}) w_i(\mathbf{x})$. -/
theorem surfaceQuadratureSum_real_eq (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    surfaceQuadratureSum θ h Γ n f =
      ∑ i : Fin 3, ∑ x ∈ Γ i, f x * surfaceQuadWeight θ h i (n x) := by
  simp [surfaceQuadratureSum, mul_comm]

/-- Nonnegativity of `surfaceQuadratureSum` for nonnegative real integrands. -/
theorem surfaceQuadratureSum_nonneg {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ∀ i, ∀ x ∈ Γ i, 0 ≤ f x) : 0 ≤ surfaceQuadratureSum θ h Γ n f :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun x hx ↦
    mul_nonneg (surfaceQuadWeight_nonneg θ h i (n x)) (hf i x hx)

/-- Monotonicity of `surfaceQuadratureSum` with respect to pointwise order on $\Gamma_i$. -/
theorem surfaceQuadratureSum_mono {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hfg : ∀ i, ∀ x ∈ Γ i, f x ≤ g x) :
    surfaceQuadratureSum θ h Γ n f ≤ surfaceQuadratureSum θ h Γ n g :=
  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun x hx ↦
    mul_le_mul_of_nonneg_left (hfg i x hx) (surfaceQuadWeight_nonneg θ h i (n x))

end QuadratureProperties

theorem surfaceQuadratureSum_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    (θ h : ℝ) (Γ : Fin 3 → Finset (EuclideanSpace ℝ (Fin 3)))
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f g : EuclideanSpace ℝ (Fin 3) → V) :
    surfaceQuadratureSum θ h Γ n (f - g) =
      surfaceQuadratureSum θ h Γ n f - surfaceQuadratureSum θ h Γ n g := by
  simp [surfaceQuadratureSum, smul_sub, Finset.sum_sub_distrib]

/-- Triangle-inequality bound for vector-valued surface quadrature sums. -/
theorem norm_surfaceQuadratureSum_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (θ h : ℝ) (Γ : Fin 3 → Finset (EuclideanSpace ℝ (Fin 3)))
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → V) :
    ‖surfaceQuadratureSum θ h Γ n f‖ ≤
      ∑ i : Fin 3, ∑ x ∈ Γ i, surfaceQuadWeight θ h i (n x) * ‖f x‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun x _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (surfaceQuadWeight_nonneg θ h i (n x))]))

/-- Patch-filtering invariance: restricting $\Gamma_i$ to $|n_i(\mathbf{x})| \ge \cos\theta$ leaves
`surfaceQuadratureSum` unchanged whenever $0 < \theta \le \pi$. -/
theorem surfaceQuadratureSum_filter_inCoordPatch_eq
    {V : Type*} [AddCommMonoid V] [Module ℝ V] {θ : ℝ} (hθ₀ : 0 < θ) (hθπ : θ ≤ Real.pi)
    (h : ℝ) (Γ : Fin 3 → Finset (EuclideanSpace ℝ (Fin 3)))
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → V) :
    surfaceQuadratureSum θ h (fun i ↦ (Γ i).filter (fun x ↦ Real.cos θ ≤ |n x i|)) n f =
      surfaceQuadratureSum θ h Γ n f := by
  classical
  simp only [surfaceQuadratureSum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with hx
  · rfl
  · rw [surfaceQuadWeight_eq_zero_of_abs_le_cos hθ₀ hθπ (not_le.1 hx).le, zero_smul]

/-- Strict patch-filtering invariance: restricting $\Gamma_i$ to $|n_i(\mathbf{x})| > \cos\theta$
also leaves `surfaceQuadratureSum` unchanged because weights vanish on $|n_i| = \cos\theta$. -/
theorem surfaceQuadratureSum_filter_strict_patch_eq
    {V : Type*} [AddCommMonoid V] [Module ℝ V] {θ : ℝ} (hθ₀ : 0 < θ) (hθπ : θ ≤ Real.pi)
    (h : ℝ) (Γ : Fin 3 → Finset (EuclideanSpace ℝ (Fin 3)))
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → V) :
    surfaceQuadratureSum θ h (fun i ↦ (Γ i).filter (fun x ↦ Real.cos θ < |n x i|)) n f =
      surfaceQuadratureSum θ h Γ n f := by
  classical
  simp only [surfaceQuadratureSum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with hx
  · rfl
  · rw [surfaceQuadWeight_eq_zero_of_abs_le_cos hθ₀ hθπ (not_lt.1 hx), zero_smul]

/-! ### Sublinear regularization-to-grid scaling rule -/

/-- For $\delta(h) = c h^q$ with $c > 0$ and $q < 1$, $(c h^q) / h \to +\infty$ as $h \to 0^+$. -/
theorem tendsto_sublinear_reg_div_spacing_atTop {c q : ℝ} (hc : 0 < c) (hq : q < 1) :
    Filter.Tendsto (fun h : ℝ ↦ (c * h ^ q) / h) (𝓝[>] 0) Filter.atTop := by
  refine (Filter.Tendsto.const_mul_atTop hc
    (tendsto_rpow_neg_nhdsGT_zero (sub_neg.2 hq))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [mul_div_assoc, Real.rpow_sub hh, Real.rpow_one]

/-- For $c > 0$ and $q < 1$, $(c h^q) / h$ strictly increases as $h > 0$ decreases toward $0$. -/
theorem strictAntiOn_sublinear_reg_div_spacing {c q : ℝ} (hc : 0 < c) (hq : q < 1) :
    StrictAntiOn (fun h : ℝ ↦ (c * h ^ q) / h) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy; dsimp only
  have hxeq : c * x ^ q / x = c * x ^ (q - 1) := by
    rw [mul_div_assoc, Real.rpow_sub hx, Real.rpow_one]
  have hyeq : c * y ^ q / y = c * y ^ (q - 1) := by
    rw [mul_div_assoc, Real.rpow_sub hy, Real.rpow_one]
  rw [hyeq, hxeq]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hx hxy (sub_neg.2 hq)) hc

end Papers.arxiv_2507_00156
