module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Manuel Sánchez-Cerritos,
   "Choreographies with Dihedral Symmetry in the Planar $n$-Body Problem", arXiv:2511.14170,
   https://arxiv.org/abs/2511.14170. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2511_14170.DihedralSpaces

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Homogeneous Potential, Local Lipschitz Growth, and Complete Continuity of $N$

This module formalizes under standard Lean axioms the analytical properties of the singular
$n$-body gravitational nonlinear operator $N : X \to Z$ on radially separated collision-free
sets, the reduced homogeneous potential functional $U$, the Euler homogeneity identity, the
uniform $L^2$ growth and local Lipschitz bounds, complete continuity on bounded collision-free
sets, and counterexamples documenting sign, scaling, and collision-exclusion subtleties in the
source text.

## Main declarations

* `radialSepSet`, `closedRadialSepSet`, `isOpen_radialSepSet`, `isClosed_closedRadialSepSet`,
  `closure_radialSepSet_subset`, `pairwise_sep_of_mem_closedRadialSepSet`: open and closed
  radially separated subsets of `PlanarH2Per T` and uniform interparticle separation.
* `contDiffOn_dihedralPointwiseForce`, `nonlinearOpN_harmonicModeH2`: $C^\infty$ smoothness of
  the pointwise reduced force on $\mathbb{R}^2 \setminus \{0\}$ and exact action of $N$ on
  circular harmonic modes.
* `dihedralPointwisePotential`, `dihedralPointwisePotential_eq_radial`,
  `dihedralPointwisePotential_smul`, `hasFDerivAt_dihedralPointwisePotential`: pointwise reduced
  potential, radial representation, degree-$-\alpha$ homogeneity, and gradient relation
  $f_N(v) = -\nabla U(v)$.
* `inner_dihedralPointwiseForce_self`, `dihedralPotentialFunctional`,
  `inner_nonlinearOpN_toL2CLM`, `dihedralPotentialFunctional_pos`,
  `inner_nonlinearOpN_toL2CLM_pos`, `inner_nonlinearOpN_toL2CLM_le_of_sep`: pointwise and $L^2$
  Euler homogeneity identities, strict positivity, and pairwise-separation upper bounds.
* `norm_nonlinearOpN_le`, `norm_nonlinearOpN_sub_le_cont`, `lipschitzOnWith_nonlinearOpN`,
  `exists_growth_lipschitz_nonlinearOpN`, `isCompact_closure_image_nonlinearOpN`: uniform $L^2$
  bound, uniform $C^0$ and $H^2_{\mathrm{per}}$ Lipschitz estimates, homogeneous-growth local
  Lipschitz bound, and complete continuity of $N$ on bounded radially separated sets.
* `origin_crossing_in_literalDihedralH2Subspace`, `nonlinearOpN_smul_pos`,
  `tendsto_norm_nonlinearOpN_smul_atTop`, `no_collisionFree_solution_of_neg_nonlinearOpN`:
  counterexamples for origin-crossing trajectories in $X_{D_3}$, singular blow-up as
  $\|u\|_{H^1} \to 0^+$, and sign incompatibility of $L u = -N(u)$.

## Source correspondence

* Section 6.1 (`FinalMawhin.tex`, lines 1185–1204): `dihedralPointwisePotential`,
  `dihedralPotentialFunctional`, `inner_nonlinearOpN_toL2CLM`.
* Section 6.2 (`FinalMawhin.tex`, lines 1207–1231): `radialSepSet`, `closedRadialSepSet`,
  `pairwise_sep_of_mem_closedRadialSepSet`, `inner_nonlinearOpN_toL2CLM_le_of_sep`.
* Sections 7.1–7.2 (`eq:N-growth-bound`, `FinalMawhin.tex`, lines 1302–1390):
  `hasFDerivAt_dihedralPointwisePotential`, `contDiffOn_dihedralPointwiseForce`,
  `norm_nonlinearOpN_le`, `isCompact_closure_image_nonlinearOpN`.
* Section 7.3 (`lem:growth-N`, `eq:N-Lip`, `FinalMawhin.tex`, lines 1394–1445):
  `norm_nonlinearOpN_sub_le_cont`, `exists_lipschitz_cont_nonlinearOpN`,
  `exists_growth_lipschitz_nonlinearOpN`.

## Formalization Notes

* **Sign in the Euler homogeneity pairing (`FinalMawhin.tex`, Section 6.1 line 1196 and Section 7
  summary (iii) line 1443)**: After repairing the double-rotated difference
  $u(t) - R_{2\pi k/n} u(t + kT/n)$ in `(eq:N-def)` (lines 535–539) to the single-rotation form
  $\sum_{k=1}^{n-1} m (u(t) - R_{2\pi k/n} u(t)) / \|u(t) - R_{2\pi k/n} u(t)\|^{\alpha + 2}$,
  the reduced interaction term satisfies $f_N(v) = -\nabla U(v)$
  (`hasFDerivAt_dihedralPointwisePotential`, matching Section 7 line 1310) rather than
  $+\nabla U(v)$ (line 1191). Since $U$ is homogeneous of degree $-\alpha$,
  $\langle \nabla U(v), v \rangle = -\alpha U(v)$ gives
  $\langle N(u), u \rangle_{L^2} = +\alpha U(u) > 0$ (`inner_nonlinearOpN_toL2CLM`,
  `inner_nonlinearOpN_toL2CLM_pos`) rather than $-\alpha U(u) \le 0$.
* **Origin-crossing trajectories in $X_{D_n}$ (`FinalMawhin.tex`, Section 6.2 lines 1216–1219 and
  Section 6.4 lines 1280–1284)**: Membership in $X_{D_n}$ and a positive $H^1_{\mathrm{per}}$ norm
  bound $\|u\|_{H^1} > \rho$ do not by themselves exclude origin crossings $u(t) = 0$ (simultaneous
  $n$-body collisions): `origin_crossing_in_literalDihedralH2Subspace` exhibits
  $u = e^{i\omega t} - e^{-2i\omega t} \in X_{D_3}$ (with arbitrary positive scaling) satisfying
  $\|u\|_{H^1} > 0$ and $u(0) = 0$. Explicit radial separation `radialSepSet` /
  `closedRadialSepSet` restores uniform interparticle separation.
* **Singular scaling of $N$ near the origin (`FinalMawhin.tex`, Section 6.4 line 1288)**: Rather
  than satisfying $N(u) = O(\|u\|_{H^1})$ as $\|u\|_{H^1} \to 0$, the homogeneous operator scales
  as $N(c u) = c^{-(\alpha + 1)} N(u)$ for $c > 0$ (`nonlinearOpN_smul_pos`), so along $c u$ with
  $u = e^{i\omega t} \in X_{D_n}$, $\|c u\|_{H^1} \to 0$ while $\|N(c u)\|_{L^2} \to +\infty$ as
  $c \to 0^+$ (`tendsto_norm_nonlinearOpN_smul_atTop`).
* **Extra minus sign in the Theorem 8.1 restatement of $N$ (`FinalMawhin.tex`, lines 1651–1655)**:
  Lines 1651–1655 prepend an extra minus sign to `(eq:N-def)` while keeping $L u = N(u)$. Because
  $\langle L u, u \rangle_{L^2} = \|D_t u\|_{L^2}^2 \ge 0$ whereas
  $\langle -N(u), u \rangle_{L^2} < 0$ on every collision-free trajectory,
  `no_collisionFree_solution_of_neg_nonlinearOpN` proves that $L u = -N(u)$ admits no
  collision-free solution in `PlanarH2Per T`.
-/

public section

open Filter MeasureTheory Set Topology UnitAddTorus
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2511_14170

/-! ### 1. Radially Separated Collision-Free Domains and Pointwise Smoothness -/

private theorem exists_evalH2_eq (T : ℝ) [hT : Fact (0 < T)] (x : UnitAddTorus (Fin 1)) :
    ∃ t : ℝ, ∀ u : PlanarH2Per T, h2ToContCLM T u x = evalH2 u t := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (x 0)
  refine ⟨r * T, fun u ↦ ?_⟩
  rw [evalH2_def]
  congr 1
  ext i
  rw [Subsingleton.elim i 0, mul_div_cancel_right₀ r hT.out.ne', hr]

private theorem evalH2_sub {T : ℝ} [Fact (0 < T)] (u v : PlanarH2Per T) (t : ℝ) :
    evalH2 (u - v) t = evalH2 u t - evalH2 v t := by
  rw [evalH2_def, map_sub, ContinuousMap.coe_sub, Pi.sub_apply, ← evalH2_def, ← evalH2_def]

private theorem evalH2_smul {T : ℝ} [Fact (0 < T)] (c : ℝ) (u : PlanarH2Per T) (t : ℝ) :
    evalH2 (c • u) t = c • evalH2 u t := by
  rw [evalH2_def, map_smul, ContinuousMap.coe_smul, Pi.smul_apply, ← evalH2_def]

private theorem continuous_eval_torus (x : UnitAddTorus (Fin 1)) :
    Continuous fun f : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2)) ↦ f x :=
  Metric.continuous_iff.mpr fun _ ε hε ↦
    ⟨ε, hε, fun _ hg ↦ (ContinuousMap.dist_apply_le_dist x).trans_lt hg⟩

private theorem rpow_mul_self_eq {a : ℝ} (ha : 0 < a) (p : ℝ) :
    a ^ p * a = a ^ (p + 1) := by
  calc
    a ^ p * a = a ^ p * a ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = a ^ (p + 1) := (Real.rpow_add ha p 1).symm

/-- Open radially separated subset $\{u \in H^2_{\mathrm{per}}([0, T]; \mathbb{R}^2) :
\forall x,\ r_* < \|u(x)\|\}$ of `PlanarH2Per T`. -/
noncomputable def radialSepSet (T : ℝ) [Fact (0 < T)] (rStar : ℝ) : Set (PlanarH2Per T) :=
  {u : PlanarH2Per T | ∀ x : UnitAddTorus (Fin 1), rStar < ‖h2ToContCLM T u x‖}

theorem radialSepSet_def (T : ℝ) [Fact (0 < T)] (rStar : ℝ) :
    radialSepSet T rStar =
      {u : PlanarH2Per T | ∀ x : UnitAddTorus (Fin 1), rStar < ‖h2ToContCLM T u x‖} := by
  rfl

@[simp, grind =]
theorem mem_radialSepSet_iff {T : ℝ} [Fact (0 < T)] {rStar : ℝ} {u : PlanarH2Per T} :
    u ∈ radialSepSet T rStar ↔ ∀ x : UnitAddTorus (Fin 1), rStar < ‖h2ToContCLM T u x‖ := by
  rfl

/-- Closed radially separated subset $\{u \in H^2_{\mathrm{per}}([0, T]; \mathbb{R}^2) :
\forall x,\ r_* \le \|u(x)\|\}$ of `PlanarH2Per T`. -/
noncomputable def closedRadialSepSet (T : ℝ) [Fact (0 < T)] (rStar : ℝ) : Set (PlanarH2Per T) :=
  {u : PlanarH2Per T | ∀ x : UnitAddTorus (Fin 1), rStar ≤ ‖h2ToContCLM T u x‖}

theorem closedRadialSepSet_def (T : ℝ) [Fact (0 < T)] (rStar : ℝ) :
    closedRadialSepSet T rStar =
      {u : PlanarH2Per T | ∀ x : UnitAddTorus (Fin 1), rStar ≤ ‖h2ToContCLM T u x‖} := by
  rfl

@[simp, grind =]
theorem mem_closedRadialSepSet_iff {T : ℝ} [Fact (0 < T)] {rStar : ℝ} {u : PlanarH2Per T} :
    u ∈ closedRadialSepSet T rStar ↔ ∀ x : UnitAddTorus (Fin 1), rStar ≤ ‖h2ToContCLM T u x‖ := by
  rfl

theorem radialSepSet_subset_closedRadialSepSet (T : ℝ) [Fact (0 < T)] (rStar : ℝ) :
    radialSepSet T rStar ⊆ closedRadialSepSet T rStar :=
  fun _ hu x ↦ (hu x).le

theorem mem_radialSepSet_iff_evalH2 {T : ℝ} [Fact (0 < T)] {rStar : ℝ} {u : PlanarH2Per T} :
    u ∈ radialSepSet T rStar ↔ ∀ t : ℝ, rStar < ‖evalH2 u t‖ :=
  ⟨fun hu t ↦ by rw [evalH2_def]; exact hu _, fun hu x ↦ by
    obtain ⟨t, ht⟩ := exists_evalH2_eq T x
    rw [ht u]; exact hu t⟩

theorem mem_closedRadialSepSet_iff_evalH2 {T : ℝ} [Fact (0 < T)] {rStar : ℝ}
    {u : PlanarH2Per T} :
    u ∈ closedRadialSepSet T rStar ↔ ∀ t : ℝ, rStar ≤ ‖evalH2 u t‖ :=
  ⟨fun hu t ↦ by rw [evalH2_def]; exact hu _, fun hu x ↦ by
    obtain ⟨t, ht⟩ := exists_evalH2_eq T x
    rw [ht u]; exact hu t⟩

/-- `radialSepSet T rStar` is open in `PlanarH2Per T`. -/
theorem isOpen_radialSepSet (T : ℝ) [Fact (0 < T)] (rStar : ℝ) :
    IsOpen (radialSepSet T rStar) := by
  have hopenC :
      IsOpen {f : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2)) | ∀ x, rStar < ‖f x‖} := by
    refine isOpen_iff_mem_nhds.mpr fun f hf ↦ ?_
    obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (continuous_norm.comp f.continuous).continuousOn
    have hx0_gt : rStar < ‖f x₀‖ := hf x₀
    rw [Metric.mem_nhds_iff]
    refine ⟨(‖f x₀‖ - rStar) / 2, by linarith, fun g hg x ↦ ?_⟩
    have hmin : ‖f x₀‖ ≤ ‖f x‖ := hx₀ (Set.mem_univ x)
    have hdist : ‖g x - f x‖ < (‖f x₀‖ - rStar) / 2 := by
      simpa [dist_eq_norm] using (ContinuousMap.dist_apply_le_dist x).trans_lt hg
    have htri : ‖f x‖ ≤ ‖g x‖ + ‖g x - f x‖ := by
      simpa [sub_add_cancel, norm_sub_rev] using norm_add_le (g x) (f x - g x)
    linarith
  exact hopenC.preimage (h2ToContCLM T).continuous

private theorem isClosed_contRadialSepSet (rStar : ℝ) :
    IsClosed {f : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2)) | ∀ x, rStar ≤ ‖f x‖} := by
  have heq : {f : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2)) | ∀ x, rStar ≤ ‖f x‖} =
      ⋂ x : UnitAddTorus (Fin 1), {f | rStar ≤ ‖f x‖} := by
    ext f; simp
  rw [heq]
  exact isClosed_iInter fun x ↦
    isClosed_le continuous_const (continuous_norm.comp (continuous_eval_torus x))

/-- `closedRadialSepSet T rStar` is closed in `PlanarH2Per T`. -/
theorem isClosed_closedRadialSepSet (T : ℝ) [Fact (0 < T)] (rStar : ℝ) :
    IsClosed (closedRadialSepSet T rStar) :=
  (isClosed_contRadialSepSet rStar).preimage (h2ToContCLM T).continuous

/-- The closure of `radialSepSet T rStar` is contained in `closedRadialSepSet T rStar`. -/
theorem closure_radialSepSet_subset (T : ℝ) [Fact (0 < T)] (rStar : ℝ) :
    closure (radialSepSet T rStar) ⊆ closedRadialSepSet T rStar :=
  (isClosed_closedRadialSepSet T rStar).closure_subset_iff.mpr
    (radialSepSet_subset_closedRadialSepSet T rStar)

theorem h2ToContCLM_ne_zero_of_mem_closedRadialSepSet {T : ℝ} [Fact (0 < T)] {rStar : ℝ}
    (hrStar : 0 < rStar) {u : PlanarH2Per T} (hu : u ∈ closedRadialSepSet T rStar)
    (x : UnitAddTorus (Fin 1)) :
    h2ToContCLM T u x ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le hrStar (hu x))

theorem rStar_le_norm_evalH2_of_mem_closedRadialSepSet {T : ℝ} [Fact (0 < T)] {rStar : ℝ}
    {u : PlanarH2Per T} (hu : u ∈ closedRadialSepSet T rStar) (t : ℝ) :
    rStar ≤ ‖evalH2 u t‖ := by
  rw [evalH2_def]
  exact hu _

/-- Uniform pairwise interparticle separation and collision exclusion on
`closedRadialSepSet T rStar` for $r_* > 0$. -/
theorem pairwise_sep_of_mem_closedRadialSepSet {T : ℝ} [Fact (0 < T)] {n : ℕ} {rStar : ℝ}
    (hrStar : 0 < rStar) {u : PlanarH2Per T} (hu : u ∈ closedRadialSepSet T rStar)
    {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    2 * rStar * Real.sin (Real.pi / (n : ℝ)) ≤
        ‖dihedralBodyConfig n (evalH2 u) i t - dihedralBodyConfig n (evalH2 u) j t‖ ∧
      dihedralBodyConfig n (evalH2 u) i t ≠ dihedralBodyConfig n (evalH2 u) j t :=
  (collision_exclusion_dihedralBodyConfig hrStar
    (rStar_le_norm_evalH2_of_mem_closedRadialSepSet hu)).1 i j hij t

/-- The pointwise reduced $n$-body force `dihedralPointwiseForce` is $C^\infty$ on
$\mathbb{R}^2 \setminus \{0\}$. -/
theorem contDiffOn_dihedralPointwiseForce (n : ℕ) (mBody α : ℝ) :
    ContDiffOn ℝ ∞ (dihedralPointwiseForce n mBody α)
      {v : EuclideanSpace ℝ (Fin 2) | v ≠ 0} := by
  have hfun : dihedralPointwiseForce n mBody α =
      fun v : EuclideanSpace ℝ (Fin 2) ↦
        (mBody * polygonForceFactor n α * ‖v‖ ^ (-(α + 2))) • v :=
    funext (dihedralPointwiseForce_eq_radial n mBody α)
  rw [hfun]
  have hnorm : ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖) {v | v ≠ 0} :=
    contDiffOn_id.norm ℝ fun _ hv ↦ hv
  have hrpow : ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖ ^ (-(α + 2))) {v | v ≠ 0} :=
    hnorm.rpow_const_of_ne fun _ hv ↦ norm_ne_zero_iff.mpr hv
  exact (contDiffOn_const.mul hrpow).smul contDiffOn_id

private theorem norm_h2ToContCLM_harmonicModeH2 (T : ℝ) [Fact (0 < T)] (k : ℤ) (r : ℝ)
    (x : UnitAddTorus (Fin 1)) :
    ‖h2ToContCLM T (harmonicModeH2 T k r) x‖ = |r| := by
  obtain ⟨t, ht⟩ := exists_evalH2_eq T x
  rw [ht (harmonicModeH2 T k r), evalH2_harmonicModeH2, norm_smul, Real.norm_eq_abs,
    norm_polarUnitVec, mul_one]

/-- Exact radial eigenmode property of `nonlinearOpN` on circular harmonic modes: for $r > 0$ and
$n \ge 2$, $N(r e^{i k \omega t}) = (m_{\mathrm{body}}\,\mathrm{polygonForceFactor}(n, \alpha)\,
r^{-(\alpha + 2)})\, (r e^{i k \omega t})$ in `PlanarL2Per T`. -/
theorem nonlinearOpN_harmonicModeH2 (T : ℝ) [Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n)
    (mBody α : ℝ) (k : ℤ) {r : ℝ} (hr : 0 < r) :
    nonlinearOpN T n mBody α (harmonicModeH2 T k r) =
      (mBody * polygonForceFactor n α * r ^ (-(α + 2))) •
        toL2CLM T (harmonicModeH2 T k r) := by
  let u := harmonicModeH2 T k r
  have hnorm : ∀ x, ‖h2ToContCLM T u x‖ = r := fun x ↦ by
    rw [norm_h2ToContCLM_harmonicModeH2, abs_of_pos hr]
  have hne : ∀ x, h2ToContCLM T u x ≠ 0 := fun x ↦
    norm_pos_iff.mp (by rw [hnorm x]; exact hr)
  apply Lp.ext
  filter_upwards [coeFn_nonlinearOpN_ae hn mBody α hne,
    Lp.coeFn_smul (mBody * polygonForceFactor n α * r ^ (-(α + 2))) (toL2CLM T u),
    coeFn_toL2CLM_ae_eq_h2ToContCLM T u] with x hxN hxsmul hxL2
  rw [hxN, dihedralPointwiseForce_eq_radial, hnorm x, hxsmul, Pi.smul_apply, hxL2]

/-! ### 2. Homogeneous Potential $U$ and Repaired Euler Homogeneity Identity -/

/-- Pointwise reduced homogeneous potential per body in the regular $n$-gon reduction:
$U_{\mathrm{red}}(v) = \frac{1}{2\alpha} \sum_{j=1}^{n-1}
\frac{m_{\mathrm{body}}}{\|v - R_{2\pi j/n} v\|^\alpha}$. -/
noncomputable def dihedralPointwisePotential (n : ℕ) (mBody α : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (2 * α)) * ∑ j ∈ Finset.Ico 1 n,
    mBody / ‖v - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) v‖ ^ α

theorem dihedralPointwisePotential_def (n : ℕ) (mBody α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    dihedralPointwisePotential n mBody α v =
      (1 / (2 * α)) * ∑ j ∈ Finset.Ico 1 n,
        mBody / ‖v - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) v‖ ^ α := by
  rfl

private theorem sum_sub_planarRot_inv_rpow (n : ℕ) (mBody α : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ∑ j ∈ Finset.Ico 1 n,
        mBody / ‖v - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) v‖ ^ α =
      2 * mBody * polygonForceFactor n α * ‖v‖ ^ (-α) := by
  have hterm : ∀ j ∈ Finset.Ico 1 n,
      mBody / ‖v - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) v‖ ^ α =
        (2 * mBody * ((2 : ℝ) ^ (-(α + 1)) *
          (Real.sin (Real.pi * (j : ℝ) / (n : ℝ))) ^ (-α))) * ‖v‖ ^ (-α) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hn : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hj.1.trans hj.2.le)
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj.1
    have hs : 0 < Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity)
        ((div_lt_iff₀ hn).mpr (mul_lt_mul_of_pos_left (by exact_mod_cast hj.2) Real.pi_pos))
    have hnorm : ‖v - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) v‖ =
        (2 * Real.sin (Real.pi * (j : ℝ) / (n : ℝ))) * ‖v‖ := by
      rw [norm_sub_planarRot_apply,
        show 2 * Real.pi * (j : ℝ) / (n : ℝ) / 2 = Real.pi * (j : ℝ) / (n : ℝ) by ring,
        abs_of_pos hs]
      ring
    have hexp2 : (2 : ℝ) ^ (-α) = 2 * (2 : ℝ) ^ (-(α + 1)) := by
      calc
        (2 : ℝ) ^ (-α) = (2 : ℝ) ^ (1 + (-(α + 1))) := by congr 1; ring
        _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(α + 1)) := Real.rpow_add two_pos 1 (-(α + 1))
        _ = 2 * (2 : ℝ) ^ (-(α + 1)) := by rw [Real.rpow_one]
    rw [div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _), hnorm,
      Real.mul_rpow (by positivity) (norm_nonneg v), Real.mul_rpow zero_le_two hs.le, hexp2]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum, ← polygonForceFactor_def]

/-- Exact radial representation of `dihedralPointwisePotential`:
$U_{\mathrm{red}}(v) = \frac{m_{\mathrm{body}}\,\mathrm{polygonForceFactor}(n, \alpha)}{\alpha}
\|v\|^{-\alpha}$. -/
theorem dihedralPointwisePotential_eq_radial (n : ℕ) (mBody α : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    dihedralPointwisePotential n mBody α v =
      (mBody * polygonForceFactor n α / α) * ‖v‖ ^ (-α) := by
  rw [dihedralPointwisePotential_def, sum_sub_planarRot_inv_rpow]
  ring

/-- `dihedralPointwisePotential` is $C^\infty$ on $\mathbb{R}^2 \setminus \{0\}$. -/
theorem contDiffOn_dihedralPointwisePotential (n : ℕ) (mBody α : ℝ) :
    ContDiffOn ℝ ∞ (dihedralPointwisePotential n mBody α)
      {v : EuclideanSpace ℝ (Fin 2) | v ≠ 0} := by
  have hfun : dihedralPointwisePotential n mBody α =
      fun v : EuclideanSpace ℝ (Fin 2) ↦
        (mBody * polygonForceFactor n α / α) * ‖v‖ ^ (-α) :=
    funext (dihedralPointwisePotential_eq_radial n mBody α)
  rw [hfun]
  have hnorm : ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖) {v | v ≠ 0} :=
    contDiffOn_id.norm ℝ fun _ hv ↦ hv
  exact contDiffOn_const.mul (hnorm.rpow_const_of_ne fun _ hv ↦ norm_ne_zero_iff.mpr hv)

/-- Positive-scalar homogeneity of degree $-\alpha$ for `dihedralPointwisePotential`. -/
theorem dihedralPointwisePotential_smul (n : ℕ) (mBody α : ℝ) {c : ℝ} (hc : 0 < c)
    (v : EuclideanSpace ℝ (Fin 2)) :
    dihedralPointwisePotential n mBody α (c • v) =
      c ^ (-α) * dihedralPointwisePotential n mBody α v := by
  rw [dihedralPointwisePotential_eq_radial, dihedralPointwisePotential_eq_radial, norm_smul,
    Real.norm_eq_abs, abs_of_pos hc, Real.mul_rpow hc.le (norm_nonneg v)]
  ring

/-- Gradient relation $f_N(v) = -\nabla U_{\mathrm{red}}(v)$ on $\mathbb{R}^2 \setminus \{0\}$ for
$\alpha \ne 0$: the Fréchet derivative of `dihedralPointwisePotential` at $v \ne 0$ is
`-(innerSL ℝ (dihedralPointwiseForce n mBody α v))`. -/
theorem hasFDerivAt_dihedralPointwisePotential (n : ℕ) (mBody : ℝ) {α : ℝ} (hα : α ≠ 0)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    HasFDerivAt (dihedralPointwisePotential n mBody α)
      (-(innerSL ℝ (dihedralPointwiseForce n mBody α v))) v := by
  have hfun : dihedralPointwisePotential n mBody α =
      fun w : EuclideanSpace ℝ (Fin 2) ↦
        (mBody * polygonForceFactor n α / α) * (‖w‖ ^ 2) ^ (-α / 2) := by
    ext w
    rw [dihedralPointwisePotential_eq_radial]
    congr 1
    rw [← Real.rpow_two ‖w‖, ← Real.rpow_mul (norm_nonneg w)]
    congr 1; ring
  have hv_sq_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ v) v := by
    simpa [two_smul] using (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hrpow : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (‖w‖ ^ 2) ^ (-α / 2))
      (((-α / 2) * (‖v‖ ^ 2) ^ (-α / 2 - 1)) • ((2 : ℝ) • innerSL ℝ v)) v :=
    hsq.rpow_const (Or.inl hv_sq_ne)
  have hmul : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        (mBody * polygonForceFactor n α / α) * (‖w‖ ^ 2) ^ (-α / 2))
      ((mBody * polygonForceFactor n α / α) •
        (((-α / 2) * (‖v‖ ^ 2) ^ (-α / 2 - 1)) • ((2 : ℝ) • innerSL ℝ v))) v :=
    hrpow.const_mul (mBody * polygonForceFactor n α / α)
  rw [← hfun] at hmul
  refine hmul.congr_fderiv ?_
  have hexp : (‖v‖ ^ 2) ^ (-α / 2 - 1) = ‖v‖ ^ (-(α + 2)) := by
    rw [← Real.rpow_two ‖v‖, ← Real.rpow_mul (norm_nonneg v)]
    congr 1; ring
  rw [smul_smul, smul_smul, dihedralPointwiseForce_eq_radial, map_smul, ← neg_smul, hexp]
  congr 1
  field_simp [hα]

/-- Pointwise radial pairing of `dihedralPointwiseForce` with $v \ne 0$ (valid for every real
exponent $\alpha$, including $\alpha = 0$). -/
theorem inner_dihedralPointwiseForce_self_eq_radial (n : ℕ) (mBody α : ℝ)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ⟪dihedralPointwiseForce n mBody α v, v⟫_ℝ =
      mBody * polygonForceFactor n α * ‖v‖ ^ (-α) := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [dihedralPointwiseForce_eq_radial, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, mul_assoc, ← Real.rpow_two ‖v‖, ← Real.rpow_add hv_pos]
  congr 2; ring

/-- Pointwise pairwise-sum identity for $\langle f_N(v), v \rangle_{\mathbb{R}}$ at $v \ne 0$
(valid for every real exponent $\alpha$). -/
theorem inner_dihedralPointwiseForce_self_eq_sum (n : ℕ) (mBody α : ℝ)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ⟪dihedralPointwiseForce n mBody α v, v⟫_ℝ =
      (1 / 2) * ∑ j ∈ Finset.Ico 1 n,
        mBody / ‖v - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) v‖ ^ α := by
  rw [inner_dihedralPointwiseForce_self_eq_radial n mBody α hv, sum_sub_planarRot_inv_rpow]
  ring

/-- Pointwise Euler homogeneity identity: for $\alpha \ne 0$ and every $v \in \mathbb{R}^2$,
$\langle f_N(v), v \rangle_{\mathbb{R}} = \alpha\,U_{\mathrm{red}}(v)$. -/
theorem inner_dihedralPointwiseForce_self (n : ℕ) (mBody : ℝ) {α : ℝ} (hα : α ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪dihedralPointwiseForce n mBody α v, v⟫_ℝ =
      α * dihedralPointwisePotential n mBody α v := by
  by_cases hv : v = 0
  · subst hv
    rw [inner_zero_right, dihedralPointwisePotential_eq_radial, norm_zero,
      Real.zero_rpow (neg_ne_zero.mpr hα), mul_zero, mul_zero]
  · rw [inner_dihedralPointwiseForce_self_eq_radial n mBody α hv,
      dihedralPointwisePotential_eq_radial]
    field_simp [hα]

/-- Integrated reduced potential functional
$U(u) = \int_0^T U_{\mathrm{red}}(u(t))\,dt$ on `PlanarH2Per T`. -/
noncomputable def dihedralPotentialFunctional (T : ℝ) [Fact (0 < T)] (n : ℕ) (mBody α : ℝ)
    (u : PlanarH2Per T) : ℝ :=
  ∫ x, dihedralPointwisePotential n mBody α (h2ToContCLM T u x)
    ∂(UnitAddTorus.periodicBoxMeasure 1 T)

theorem dihedralPotentialFunctional_def (T : ℝ) [Fact (0 < T)] (n : ℕ) (mBody α : ℝ)
    (u : PlanarH2Per T) :
    dihedralPotentialFunctional T n mBody α u =
      ∫ x, dihedralPointwisePotential n mBody α (h2ToContCLM T u x)
        ∂(UnitAddTorus.periodicBoxMeasure 1 T) := by
  rfl

private theorem measureReal_univ_periodicBoxMeasure (T : ℝ) [hT : Fact (0 < T)] :
    (UnitAddTorus.periodicBoxMeasure 1 T).real Set.univ = T := by
  rw [Measure.real, UnitAddTorus.periodicBoxMeasure_def, smul_apply, smul_eq_mul,
    MeasureTheory.measure_univ, mul_one, pow_one, ENNReal.toReal_ofReal hT.out.le]

/-- Radial integral representation of $\langle N(u), u \rangle_{L^2}$ on collision-free
trajectories (valid for all $\alpha \in \mathbb{R}$). -/
theorem inner_nonlinearOpN_toL2CLM_eq_radial_integral {T : ℝ} [Fact (0 < T)] {n : ℕ}
    (hn : 2 ≤ n) (mBody α : ℝ) {u : PlanarH2Per T} (hne : ∀ x, h2ToContCLM T u x ≠ 0) :
    ⟪nonlinearOpN T n mBody α u, toL2CLM T u⟫_ℝ =
      mBody * polygonForceFactor n α *
        ∫ x, ‖h2ToContCLM T u x‖ ^ (-α) ∂(UnitAddTorus.periodicBoxMeasure 1 T) := by
  rw [L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_nonlinearOpN_ae hn mBody α hne,
    coeFn_toL2CLM_ae_eq_h2ToContCLM T u] with x hxN hxL2
  rw [hxN, hxL2, inner_dihedralPointwiseForce_self_eq_radial n mBody α (hne x)]

/-- Pairwise-sum integral representation of $\langle N(u), u \rangle_{L^2}$ on collision-free
trajectories (valid for all $\alpha \in \mathbb{R}$). -/
theorem inner_nonlinearOpN_toL2CLM_eq_sum_integral {T : ℝ} [Fact (0 < T)] {n : ℕ}
    (hn : 2 ≤ n) (mBody α : ℝ) {u : PlanarH2Per T} (hne : ∀ x, h2ToContCLM T u x ≠ 0) :
    ⟪nonlinearOpN T n mBody α u, toL2CLM T u⟫_ℝ =
      ∫ x, (1 / 2) * ∑ j ∈ Finset.Ico 1 n,
        mBody / ‖h2ToContCLM T u x -
          planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) (h2ToContCLM T u x)‖ ^ α
        ∂(UnitAddTorus.periodicBoxMeasure 1 T) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_nonlinearOpN_ae hn mBody α hne,
    coeFn_toL2CLM_ae_eq_h2ToContCLM T u] with x hxN hxL2
  rw [hxN, hxL2, inner_dihedralPointwiseForce_self_eq_sum n mBody α (hne x)]

/-- **Repaired $L^2$ Euler homogeneity identity**: for $n \ge 2$, $\alpha \ne 0$, and any
origin-avoiding trajectory $u \in H^2_{\mathrm{per}}([0, T]; \mathbb{R}^2)$,
$\langle N(u), u \rangle_{L^2} = +\alpha\,U(u)$. -/
theorem inner_nonlinearOpN_toL2CLM {T : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n) (mBody : ℝ)
    {α : ℝ} (hα : α ≠ 0) {u : PlanarH2Per T} (hne : ∀ x, h2ToContCLM T u x ≠ 0) :
    ⟪nonlinearOpN T n mBody α u, toL2CLM T u⟫_ℝ =
      α * dihedralPotentialFunctional T n mBody α u := by
  rw [L2.inner_def, dihedralPotentialFunctional_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_nonlinearOpN_ae hn mBody α hne,
    coeFn_toL2CLM_ae_eq_h2ToContCLM T u] with x hxN hxL2
  rw [hxN, hxL2, inner_dihedralPointwiseForce_self n mBody hα]

private theorem integral_norm_rpow_pos {T : ℝ} [hT : Fact (0 < T)] (α : ℝ)
    {u : PlanarH2Per T} (hne : ∀ x, h2ToContCLM T u x ≠ 0) :
    0 < ∫ x, ‖h2ToContCLM T u x‖ ^ (-α) ∂(UnitAddTorus.periodicBoxMeasure 1 T) := by
  let g : UnitAddTorus (Fin 1) → ℝ := fun x ↦ ‖h2ToContCLM T u x‖ ^ (-α)
  have hg_cont : Continuous g :=
    (continuous_norm.comp (h2ToContCLM T u).continuous).rpow_const fun x ↦
      Or.inl (norm_ne_zero_iff.mpr (hne x))
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg_cont.continuousOn
  have hg_pos : 0 < g x₀ := Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne x₀)) (-α)
  have hle : ∫ _x, g x₀ ∂(UnitAddTorus.periodicBoxMeasure 1 T) ≤
      ∫ x, g x ∂(UnitAddTorus.periodicBoxMeasure 1 T) :=
    integral_mono (integrable_const (g x₀))
      (hg_cont.integrable_of_hasCompactSupport (.of_compactSpace _))
      fun x ↦ hx₀ (Set.mem_univ x)
  have hconst : ∫ _x, g x₀ ∂(UnitAddTorus.periodicBoxMeasure 1 T) = T * g x₀ := by
    rw [integral_const, measureReal_univ_periodicBoxMeasure T, smul_eq_mul]
  linarith [mul_pos hT.out hg_pos]

/-- Strict positivity of the reduced potential functional $U(u) > 0$ for $n \ge 2$,
$m_{\mathrm{body}} > 0$, $\alpha > 0$, and any origin-avoiding $u$. -/
theorem dihedralPotentialFunctional_pos {T : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n)
    {mBody α : ℝ} (hm : 0 < mBody) (hα : 0 < α) {u : PlanarH2Per T}
    (hne : ∀ x, h2ToContCLM T u x ≠ 0) :
    0 < dihedralPotentialFunctional T n mBody α u := by
  have heq : dihedralPotentialFunctional T n mBody α u =
      (mBody * polygonForceFactor n α / α) *
        ∫ x, ‖h2ToContCLM T u x‖ ^ (-α) ∂(UnitAddTorus.periodicBoxMeasure 1 T) := by
    rw [dihedralPotentialFunctional_def, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦
      dihedralPointwisePotential_eq_radial n mBody α _)
  rw [heq]
  exact mul_pos (div_pos (mul_pos hm (polygonForceFactor_pos hn α)) hα)
    (integral_norm_rpow_pos α hne)

/-- Strict positivity $\langle N(u), u \rangle_{L^2} > 0$ for $n \ge 2$, $m_{\mathrm{body}} > 0$,
any real exponent $\alpha$, and any origin-avoiding $u \in H^2_{\mathrm{per}}$. -/
theorem inner_nonlinearOpN_toL2CLM_pos {T : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n)
    {mBody : ℝ} (hm : 0 < mBody) (α : ℝ) {u : PlanarH2Per T}
    (hne : ∀ x, h2ToContCLM T u x ≠ 0) :
    0 < ⟪nonlinearOpN T n mBody α u, toL2CLM T u⟫_ℝ := by
  rw [inner_nonlinearOpN_toL2CLM_eq_radial_integral hn mBody α hne]
  exact mul_pos (mul_pos hm (polygonForceFactor_pos hn α)) (integral_norm_rpow_pos α hne)

/-- Pairwise interparticle separation upper bound on $\langle N(u), u \rangle_{L^2}$: for $n \ge 2$,
if every rotated chord satisfies $\|u(t) - R_{2\pi j/n} u(t)\| \ge \rho > 0$ for $1 \le j < n$,
then $\langle N(u), u \rangle_{L^2} \le \frac{T m_{\mathrm{body}} (n - 1)}{2 \rho^\alpha} \le
\frac{T m_{\mathrm{body}} n (n - 1)}{2 \rho^\alpha}$. -/
theorem inner_nonlinearOpN_toL2CLM_le_of_sep {T : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n)
    {mBody α ρ : ℝ} (hm : 0 ≤ mBody) (hα : 0 ≤ α) (hρ : 0 < ρ) {u : PlanarH2Per T}
    (hsep : ∀ t : ℝ, ∀ j ∈ Finset.Ico 1 n,
      ρ ≤ ‖evalH2 u t - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) (evalH2 u t)‖) :
    ⟪nonlinearOpN T n mBody α u, toL2CLM T u⟫_ℝ ≤
        T * mBody * ((n - 1 : ℕ) : ℝ) / (2 * ρ ^ α) ∧
      ⟪nonlinearOpN T n mBody α u, toL2CLM T u⟫_ℝ ≤
        T * mBody * (n : ℝ) * ((n - 1 : ℕ) : ℝ) / (2 * ρ ^ α) := by
  have hρa : 0 < ρ ^ α := Real.rpow_pos_of_pos hρ α
  have hstep_n : T * mBody * ((n - 1 : ℕ) : ℝ) / (2 * ρ ^ α) ≤
      T * mBody * (n : ℝ) * ((n - 1 : ℕ) : ℝ) / (2 * ρ ^ α) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hbase : 0 ≤ T * mBody * ((n - 1 : ℕ) : ℝ) := by
      have : 0 < T := Fact.out
      positivity
    calc
      T * mBody * ((n - 1 : ℕ) : ℝ) = 1 * (T * mBody * ((n - 1 : ℕ) : ℝ)) := (one_mul _).symm
      _ ≤ (n : ℝ) * (T * mBody * ((n - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hn1 hbase
      _ = T * mBody * (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by ring
  suffices hmain : ⟪nonlinearOpN T n mBody α u, toL2CLM T u⟫_ℝ ≤
      T * mBody * ((n - 1 : ℕ) : ℝ) / (2 * ρ ^ α) from ⟨hmain, hmain.trans hstep_n⟩
  have hne_t : ∀ t : ℝ, evalH2 u t ≠ 0 := fun t ht ↦ by
    have h1 := hsep t 1 (Finset.mem_Ico.mpr ⟨le_rfl, hn⟩)
    rw [ht, map_zero, sub_self, norm_zero] at h1
    linarith
  have hne : ∀ x, h2ToContCLM T u x ≠ 0 := (forall_h2ToContCLM_ne_zero_iff u).mpr hne_t
  rw [inner_nonlinearOpN_toL2CLM_eq_sum_integral hn mBody α hne]
  let g : UnitAddTorus (Fin 1) → ℝ := fun x ↦
    (1 / 2) * ∑ j ∈ Finset.Ico 1 n,
      mBody / ‖h2ToContCLM T u x -
        planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) (h2ToContCLM T u x)‖ ^ α
  have hg_cont : Continuous g := by
    have hg_rad : g = fun x ↦ mBody * polygonForceFactor n α * ‖h2ToContCLM T u x‖ ^ (-α) :=
      funext fun x ↦ by dsimp only [g]; rw [sum_sub_planarRot_inv_rpow]; ring
    rw [hg_rad]
    exact continuous_const.mul
      ((continuous_norm.comp (h2ToContCLM T u).continuous).rpow_const fun x ↦
        Or.inl (norm_ne_zero_iff.mpr (hne x)))
  have hg_le : ∀ x, g x ≤ mBody * ((n - 1 : ℕ) : ℝ) / (2 * ρ ^ α) := fun x ↦ by
    obtain ⟨t, ht⟩ := exists_evalH2_eq T x
    dsimp only [g]
    rw [ht u]
    have hsum_le : ∑ j ∈ Finset.Ico 1 n,
          mBody / ‖evalH2 u t - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) (evalH2 u t)‖ ^ α ≤
        ∑ _j ∈ Finset.Ico 1 n, (mBody / ρ ^ α) :=
      Finset.sum_le_sum fun j hj ↦
        div_le_div_of_nonneg_left hm hρa (Real.rpow_le_rpow hρ.le (hsep t j hj) hα)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_le
    calc
      (1 / 2) * ∑ j ∈ Finset.Ico 1 n,
            mBody / ‖evalH2 u t -
              planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) (evalH2 u t)‖ ^ α ≤
          (1 / 2) * (((n - 1 : ℕ) : ℝ) * (mBody / ρ ^ α)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = mBody * ((n - 1 : ℕ) : ℝ) / (2 * ρ ^ α) := by ring
  calc
    ∫ x, g x ∂(UnitAddTorus.periodicBoxMeasure 1 T) ≤
        ∫ _x, (mBody * ((n - 1 : ℕ) : ℝ) / (2 * ρ ^ α))
          ∂(UnitAddTorus.periodicBoxMeasure 1 T) :=
      integral_mono (hg_cont.integrable_of_hasCompactSupport (.of_compactSpace _))
        (integrable_const _) hg_le
    _ = T * (mBody * ((n - 1 : ℕ) : ℝ) / (2 * ρ ^ α)) := by
      rw [integral_const, measureReal_univ_periodicBoxMeasure T, smul_eq_mul]
    _ = T * mBody * ((n - 1 : ℕ) : ℝ) / (2 * ρ ^ α) := by ring

/-- Pairwise separation upper bound on $\alpha\,U(u)$ for $n \ge 2$ and $\alpha > 0$. -/
theorem mul_dihedralPotentialFunctional_le_of_sep {T : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n)
    {mBody α ρ : ℝ} (hm : 0 ≤ mBody) (hα : 0 < α) (hρ : 0 < ρ) {u : PlanarH2Per T}
    (hsep : ∀ t : ℝ, ∀ j ∈ Finset.Ico 1 n,
      ρ ≤ ‖evalH2 u t - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) (evalH2 u t)‖) :
    α * dihedralPotentialFunctional T n mBody α u ≤
        T * mBody * ((n - 1 : ℕ) : ℝ) / (2 * ρ ^ α) ∧
      α * dihedralPotentialFunctional T n mBody α u ≤
        T * mBody * (n : ℝ) * ((n - 1 : ℕ) : ℝ) / (2 * ρ ^ α) := by
  have hne_t : ∀ t : ℝ, evalH2 u t ≠ 0 := fun t ht ↦ by
    have h1 := hsep t 1 (Finset.mem_Ico.mpr ⟨le_rfl, hn⟩)
    rw [ht, map_zero, sub_self, norm_zero] at h1
    linarith
  have hne : ∀ x, h2ToContCLM T u x ≠ 0 := (forall_h2ToContCLM_ne_zero_iff u).mpr hne_t
  rw [← inner_nonlinearOpN_toL2CLM hn mBody hα.ne' hne]
  exact inner_nonlinearOpN_toL2CLM_le_of_sep hn hm hα.le hρ hsep

/-! ### 3. Growth Bound, Local Lipschitz Estimate, and Complete Continuity of $N$ -/

private theorem norm_toLp_periodicBoxMeasure_le (T : ℝ) [hT : Fact (0 < T)]
    (f : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2))) :
    ‖ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin 2)) 2
        (UnitAddTorus.periodicBoxMeasure 1 T) ℝ f‖ ≤
      Real.sqrt T * ‖f‖ := by
  have hvol : (MeasureTheory.measureUnivNNReal (UnitAddTorus.periodicBoxMeasure 1 T) : ℝ) = T := by
    have h1 : (MeasureTheory.measureUnivNNReal (UnitAddTorus.periodicBoxMeasure 1 T) : ℝ≥0∞) =
        ENNReal.ofReal T := by
      rw [MeasureTheory.coe_measureUnivNNReal, UnitAddTorus.periodicBoxMeasure_def, smul_apply,
        smul_eq_mul, MeasureTheory.measure_univ, mul_one, pow_one]
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.coe_toReal, ENNReal.toReal_ofReal hT.out.le] at h2
  have hop : ‖(ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin 2)) 2
        (UnitAddTorus.periodicBoxMeasure 1 T) ℝ)‖ ≤ Real.sqrt T := by
    have h0 := ContinuousMap.toLp_norm_le (α := UnitAddTorus (Fin 1))
      (E := EuclideanSpace ℝ (Fin 2)) (𝕜 := ℝ) (p := 2)
      (μ := UnitAddTorus.periodicBoxMeasure 1 T)
    have hpow : ((MeasureTheory.measureUnivNNReal (UnitAddTorus.periodicBoxMeasure 1 T) :
        ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹) = Real.sqrt T := by
      rw [hvol, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
      norm_num
    have h0' : ‖(ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin 2)) 2
          (UnitAddTorus.periodicBoxMeasure 1 T) ℝ)‖ ≤
        ((MeasureTheory.measureUnivNNReal (UnitAddTorus.periodicBoxMeasure 1 T) : ℝ) ^
          (2 : ℝ≥0∞).toReal⁻¹) := by
      simpa [NNReal.coe_rpow] using h0
    exact h0'.trans_eq hpow
  exact ((ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin 2)) 2
    (UnitAddTorus.periodicBoxMeasure 1 T) ℝ).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg f))

private noncomputable def contNemytskii (T : ℝ) (n : ℕ) (mBody α : ℝ)
    (f : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2))) : PlanarL2Per T := by
  classical
  exact if hf : ∀ x, f x ≠ 0 then
    ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin 2)) 2
      (UnitAddTorus.periodicBoxMeasure 1 T) ℝ
      ⟨fun x ↦ dihedralPointwiseForce n mBody α (f x),
        (contDiffOn_dihedralPointwiseForce n mBody α).continuousOn.comp_continuous
          f.continuous hf⟩
  else 0

private theorem contNemytskii_of_ne_zero (T : ℝ) (n : ℕ) (mBody α : ℝ)
    {f : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2))} (hf : ∀ x, f x ≠ 0) :
    contNemytskii T n mBody α f =
      ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin 2)) 2
        (UnitAddTorus.periodicBoxMeasure 1 T) ℝ
        ⟨fun x ↦ dihedralPointwiseForce n mBody α (f x),
          (contDiffOn_dihedralPointwiseForce n mBody α).continuousOn.comp_continuous
            f.continuous hf⟩ := by
  classical
  dsimp only [contNemytskii]
  split_ifs
  rfl

private theorem nonlinearOpN_eq_contNemytskii {T : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n)
    (mBody α : ℝ) {u : PlanarH2Per T} (hne : ∀ x, h2ToContCLM T u x ≠ 0) :
    nonlinearOpN T n mBody α u = contNemytskii T n mBody α (h2ToContCLM T u) := by
  rw [contNemytskii_of_ne_zero T n mBody α hne]
  apply Lp.ext
  filter_upwards [coeFn_nonlinearOpN_ae hn mBody α hne,
    ContinuousMap.coeFn_toLp (p := 2) (μ := UnitAddTorus.periodicBoxMeasure 1 T) (𝕜 := ℝ)
      ⟨fun x ↦ dihedralPointwiseForce n mBody α (h2ToContCLM T u x),
        (contDiffOn_dihedralPointwiseForce n mBody α).continuousOn.comp_continuous
          (h2ToContCLM T u).continuous hne⟩] with x hx1 hx2
  exact hx1.trans hx2.symm

private theorem norm_dihedralPointwiseForce_eq {n : ℕ} (hn : 2 ≤ n) (mBody α : ℝ)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ‖dihedralPointwiseForce n mBody α v‖ =
      |mBody| * polygonForceFactor n α * ‖v‖ ^ (-(α + 1)) := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hp_pos : 0 < polygonForceFactor n α := polygonForceFactor_pos hn α
  have hr_pos : 0 < ‖v‖ ^ (-(α + 2)) := Real.rpow_pos_of_pos hv_pos _
  rw [dihedralPointwiseForce_eq_radial, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos hp_pos, abs_of_pos hr_pos, mul_assoc (_ * _), rpow_mul_self_eq hv_pos]
  congr 2; ring

/-- Uniform $L^2$ growth bound on `nonlinearOpN` over `closedRadialSepSet T rStar`: for $n \ge 2$,
$r_* > 0$, and $\alpha + 1 \ge 0$,
$\|N(u)\|_{L^2} \le \sqrt{T}\,|m_{\mathrm{body}}|\,\mathrm{polygonForceFactor}(n, \alpha)\,
r_*^{-(\alpha + 1)}$. -/
theorem norm_nonlinearOpN_le {T : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n) (mBody : ℝ)
    {α rStar : ℝ} (hrStar : 0 < rStar) (hα : 0 ≤ α + 1) {u : PlanarH2Per T}
    (hu : u ∈ closedRadialSepSet T rStar) :
    ‖nonlinearOpN T n mBody α u‖ ≤
      Real.sqrt T * |mBody| * polygonForceFactor n α * rStar ^ (-(α + 1)) := by
  have hne : ∀ x, h2ToContCLM T u x ≠ 0 :=
    h2ToContCLM_ne_zero_of_mem_closedRadialSepSet hrStar hu
  let f : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun x ↦ dihedralPointwiseForce n mBody α (h2ToContCLM T u x),
      (contDiffOn_dihedralPointwiseForce n mBody α).continuousOn.comp_continuous
        (h2ToContCLM T u).continuous hne⟩
  have hN : nonlinearOpN T n mBody α u =
      ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin 2)) 2
        (UnitAddTorus.periodicBoxMeasure 1 T) ℝ f := by
    rw [nonlinearOpN_eq_contNemytskii hn mBody α hne, contNemytskii_of_ne_zero T n mBody α hne]
  have hf_le : ‖f‖ ≤ |mBody| * polygonForceFactor n α * rStar ^ (-(α + 1)) := by
    have hM_nn : 0 ≤ |mBody| * polygonForceFactor n α * rStar ^ (-(α + 1)) :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (polygonForceFactor_pos hn α).le)
        (Real.rpow_nonneg hrStar.le _)
    rw [ContinuousMap.norm_le _ hM_nn]
    intro x
    change ‖dihedralPointwiseForce n mBody α (h2ToContCLM T u x)‖ ≤ _
    rw [norm_dihedralPointwiseForce_eq hn mBody α (hne x)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hrStar (hu x) (neg_nonpos.mpr hα))
      (mul_nonneg (abs_nonneg _) (polygonForceFactor_pos hn α).le)
  rw [hN]
  calc
    ‖ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin 2)) 2
        (UnitAddTorus.periodicBoxMeasure 1 T) ℝ f‖ ≤ Real.sqrt T * ‖f‖ :=
      norm_toLp_periodicBoxMeasure_le T f
    _ ≤ Real.sqrt T * (|mBody| * polygonForceFactor n α * rStar ^ (-(α + 1))) :=
      mul_le_mul_of_nonneg_left hf_le (Real.sqrt_nonneg T)
    _ = Real.sqrt T * |mBody| * polygonForceFactor n α * rStar ^ (-(α + 1)) := by ring

private theorem norm_radial_rpow_smul_sub_le {α rStar : ℝ} (hrStar : 0 < rStar) (hα : 0 ≤ α)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : rStar ≤ ‖x‖) (hy : rStar ≤ ‖y‖) :
    ‖(‖x‖ ^ (-(α + 2))) • x - (‖y‖ ^ (-(α + 2))) • y‖ ≤
      (2 * α + 5) * rStar ^ (-(α + 2)) * ‖x - y‖ := by
  wlog hxy : ‖x‖ ≤ ‖y‖ generalizing x y
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact this hy hx (le_of_not_ge hxy)
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hrStar hx
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hx_pos hxy
  by_cases h2 : 2 * ‖x‖ < ‖y‖
  · have htri : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
      have h := norm_add_le (y - x) x
      rw [sub_add_cancel, norm_sub_rev] at h
      linarith
    have hr_le_diff : rStar ≤ ‖x - y‖ := by linarith
    have hnorm_gx : ‖(‖x‖ ^ (-(α + 2))) • x‖ ≤ rStar ^ (-(α + 1)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx_pos _),
        rpow_mul_self_eq hx_pos, show -(α + 2) + 1 = -(α + 1) by ring]
      exact Real.rpow_le_rpow_of_nonpos hrStar hx (by linarith)
    have hnorm_gy : ‖(‖y‖ ^ (-(α + 2))) • y‖ ≤ rStar ^ (-(α + 1)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hy_pos _),
        rpow_mul_self_eq hy_pos, show -(α + 2) + 1 = -(α + 1) by ring]
      exact Real.rpow_le_rpow_of_nonpos hrStar hy (by linarith)
    have hr_split : rStar ^ (-(α + 1)) = rStar ^ (-(α + 2)) * rStar := by
      rw [rpow_mul_self_eq hrStar]; congr 1; ring
    have hr_pos_pow : 0 ≤ rStar ^ (-(α + 2)) := Real.rpow_nonneg hrStar.le _
    calc
      ‖(‖x‖ ^ (-(α + 2))) • x - (‖y‖ ^ (-(α + 2))) • y‖ ≤
          ‖(‖x‖ ^ (-(α + 2))) • x‖ + ‖(‖y‖ ^ (-(α + 2))) • y‖ := norm_sub_le _ _
      _ ≤ rStar ^ (-(α + 1)) + rStar ^ (-(α + 1)) := add_le_add hnorm_gx hnorm_gy
      _ = 2 * rStar ^ (-(α + 2)) * rStar := by rw [hr_split]; ring
      _ ≤ 2 * rStar ^ (-(α + 2)) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hr_le_diff (by positivity)
      _ ≤ (2 * α + 5) * rStar ^ (-(α + 2)) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hr_pos_pow)
          (norm_nonneg _)
  · push Not at h2
    have hdecomp : (‖x‖ ^ (-(α + 2))) • x - (‖y‖ ^ (-(α + 2))) • y =
        (‖x‖ ^ (-(α + 2))) • (x - y) +
          (‖x‖ ^ (-(α + 2)) - ‖y‖ ^ (-(α + 2))) • y := by
      module
    have hterm1 : ‖(‖x‖ ^ (-(α + 2))) • (x - y)‖ ≤ rStar ^ (-(α + 2)) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hrStar hx (by linarith)) (norm_nonneg _)
    let φ : ℝ → ℝ := fun r ↦ r ^ (-(α + 2))
    have hφ_diff : ∀ r ∈ Set.Ici ‖x‖, DifferentiableAt ℝ φ r := fun r hr ↦
      Real.differentiableAt_rpow_const_of_ne (-(α + 2)) (lt_of_lt_of_le hx_pos hr).ne'
    have hφ_deriv : ∀ r ∈ Set.Ici ‖x‖, ‖deriv φ r‖ ≤ (α + 2) * ‖x‖ ^ (-(α + 3)) := fun r hr ↦ by
      have hr_pos : 0 < r := lt_of_lt_of_le hx_pos hr
      dsimp only [φ]
      rw [Real.deriv_rpow_const r (-(α + 2)), Real.norm_eq_abs, abs_mul,
        abs_of_neg (by linarith : -(α + 2) < 0), neg_neg,
        abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
        show -(α + 2) - 1 = -(α + 3) by ring]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hx_pos hr (by linarith)) (by linarith)
    have hmvt : ‖φ ‖y‖ - φ ‖x‖‖ ≤ (α + 2) * ‖x‖ ^ (-(α + 3)) * ‖‖y‖ - ‖x‖‖ :=
      (convex_Ici ‖x‖).norm_image_sub_le_of_norm_deriv_le hφ_diff hφ_deriv le_rfl hxy
    have habs_diff : |‖x‖ ^ (-(α + 2)) - ‖y‖ ^ (-(α + 2))| ≤
        (α + 2) * ‖x‖ ^ (-(α + 3)) * ‖x - y‖ := by
      have hmvt' : |‖x‖ ^ (-(α + 2)) - ‖y‖ ^ (-(α + 2))| ≤
          (α + 2) * ‖x‖ ^ (-(α + 3)) * |‖x‖ - ‖y‖| := by
        simpa [φ, Real.norm_eq_abs, abs_sub_comm] using hmvt
      exact hmvt'.trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y)
        (mul_nonneg (by linarith) (Real.rpow_nonneg hx_pos.le _)))
    have hpow_x : ‖x‖ ^ (-(α + 3)) * ‖x‖ = ‖x‖ ^ (-(α + 2)) := by
      rw [rpow_mul_self_eq hx_pos]; congr 1; ring
    have hterm2 : ‖(‖x‖ ^ (-(α + 2)) - ‖y‖ ^ (-(α + 2))) • y‖ ≤
        (2 * α + 4) * rStar ^ (-(α + 2)) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |‖x‖ ^ (-(α + 2)) - ‖y‖ ^ (-(α + 2))| * ‖y‖ ≤
            ((α + 2) * ‖x‖ ^ (-(α + 3)) * ‖x - y‖) * (2 * ‖x‖) :=
          mul_le_mul habs_diff h2 (norm_nonneg _)
            (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hx_pos.le _))
              (norm_nonneg _))
        _ = (2 * α + 4) * (‖x‖ ^ (-(α + 3)) * ‖x‖) * ‖x - y‖ := by ring
        _ = (2 * α + 4) * ‖x‖ ^ (-(α + 2)) * ‖x - y‖ := by rw [hpow_x]
        _ ≤ (2 * α + 4) * rStar ^ (-(α + 2)) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hrStar hx (by linarith)) (by linarith))
            (norm_nonneg _)
    rw [hdecomp]
    calc
      ‖(‖x‖ ^ (-(α + 2))) • (x - y) + (‖x‖ ^ (-(α + 2)) - ‖y‖ ^ (-(α + 2))) • y‖ ≤
          ‖(‖x‖ ^ (-(α + 2))) • (x - y)‖ + ‖(‖x‖ ^ (-(α + 2)) - ‖y‖ ^ (-(α + 2))) • y‖ :=
        norm_add_le _ _
      _ ≤ rStar ^ (-(α + 2)) * ‖x - y‖ + (2 * α + 4) * rStar ^ (-(α + 2)) * ‖x - y‖ :=
        add_le_add hterm1 hterm2
      _ = (2 * α + 5) * rStar ^ (-(α + 2)) * ‖x - y‖ := by ring

/-- Pointwise Lipschitz bound for `dihedralPointwiseForce` on
$\{v \in \mathbb{R}^2 : r_* \le \|v\|\}$ for $n \ge 2$, $r_* > 0$, and $\alpha \ge 0$. -/
theorem norm_dihedralPointwiseForce_sub_le {n : ℕ} (hn : 2 ≤ n) (mBody : ℝ) {α rStar : ℝ}
    (hrStar : 0 < rStar) (hα : 0 ≤ α) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : rStar ≤ ‖x‖) (hy : rStar ≤ ‖y‖) :
    ‖dihedralPointwiseForce n mBody α x - dihedralPointwiseForce n mBody α y‖ ≤
      |mBody| * polygonForceFactor n α * (2 * α + 5) * rStar ^ (-(α + 2)) * ‖x - y‖ := by
  have hsub : dihedralPointwiseForce n mBody α x - dihedralPointwiseForce n mBody α y =
      (mBody * polygonForceFactor n α) •
        ((‖x‖ ^ (-(α + 2))) • x - (‖y‖ ^ (-(α + 2))) • y) := by
    rw [dihedralPointwiseForce_eq_radial, dihedralPointwiseForce_eq_radial, smul_sub,
      smul_smul, smul_smul]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (polygonForceFactor_pos hn α)]
  calc
    |mBody| * polygonForceFactor n α *
        ‖(‖x‖ ^ (-(α + 2))) • x - (‖y‖ ^ (-(α + 2))) • y‖ ≤
      |mBody| * polygonForceFactor n α *
        ((2 * α + 5) * rStar ^ (-(α + 2)) * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (norm_radial_rpow_smul_sub_le hrStar hα hx hy)
        (mul_nonneg (abs_nonneg _) (polygonForceFactor_pos hn α).le)
    _ = |mBody| * polygonForceFactor n α * (2 * α + 5) * rStar ^ (-(α + 2)) * ‖x - y‖ := by
      ring

/-- Explicit uniform $C^0$-Lipschitz bound for `nonlinearOpN` on `closedRadialSepSet T rStar`:
for $n \ge 2$, $r_* > 0$, and $\alpha \ge 0$,
$\|N(u) - N(v)\|_{L^2} \le \sqrt{T}\,|m_{\mathrm{body}}|\,\mathrm{polygonForceFactor}(n, \alpha)\,
(2\alpha + 5)\,r_*^{-(\alpha + 2)}\,\|u - v\|_{C^0}$. -/
theorem norm_nonlinearOpN_sub_le_cont {T : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n) (mBody : ℝ)
    {α rStar : ℝ} (hrStar : 0 < rStar) (hα : 0 ≤ α) {u v : PlanarH2Per T}
    (hu : u ∈ closedRadialSepSet T rStar) (hv : v ∈ closedRadialSepSet T rStar) :
    ‖nonlinearOpN T n mBody α u - nonlinearOpN T n mBody α v‖ ≤
      (Real.sqrt T * |mBody| * polygonForceFactor n α * (2 * α + 5) * rStar ^ (-(α + 2))) *
        ‖h2ToContCLM T u - h2ToContCLM T v‖ := by
  have hne_u := h2ToContCLM_ne_zero_of_mem_closedRadialSepSet hrStar hu
  have hne_v := h2ToContCLM_ne_zero_of_mem_closedRadialSepSet hrStar hv
  let fu : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun x ↦ dihedralPointwiseForce n mBody α (h2ToContCLM T u x),
      (contDiffOn_dihedralPointwiseForce n mBody α).continuousOn.comp_continuous
        (h2ToContCLM T u).continuous hne_u⟩
  let fv : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun x ↦ dihedralPointwiseForce n mBody α (h2ToContCLM T v x),
      (contDiffOn_dihedralPointwiseForce n mBody α).continuousOn.comp_continuous
        (h2ToContCLM T v).continuous hne_v⟩
  have hNu : nonlinearOpN T n mBody α u =
      ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin 2)) 2
        (UnitAddTorus.periodicBoxMeasure 1 T) ℝ fu := by
    rw [nonlinearOpN_eq_contNemytskii hn mBody α hne_u, contNemytskii_of_ne_zero T n mBody α hne_u]
  have hNv : nonlinearOpN T n mBody α v =
      ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin 2)) 2
        (UnitAddTorus.periodicBoxMeasure 1 T) ℝ fv := by
    rw [nonlinearOpN_eq_contNemytskii hn mBody α hne_v, contNemytskii_of_ne_zero T n mBody α hne_v]
  let K₀ : ℝ := |mBody| * polygonForceFactor n α * (2 * α + 5) * rStar ^ (-(α + 2))
  have hK₀ : 0 ≤ K₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (polygonForceFactor_pos hn α).le)
      (by linarith)) (Real.rpow_nonneg hrStar.le _)
  have hcont_le : ‖fu - fv‖ ≤ K₀ * ‖h2ToContCLM T u - h2ToContCLM T v‖ := by
    rw [ContinuousMap.norm_le _ (mul_nonneg hK₀ (norm_nonneg _))]
    intro x
    change ‖dihedralPointwiseForce n mBody α (h2ToContCLM T u x) -
        dihedralPointwiseForce n mBody α (h2ToContCLM T v x)‖ ≤ _
    exact (norm_dihedralPointwiseForce_sub_le hn mBody hrStar hα (hu x) (hv x)).trans
      (mul_le_mul_of_nonneg_left
        (ContinuousMap.norm_coe_le_norm (h2ToContCLM T u - h2ToContCLM T v) x) hK₀)
  rw [hNu, hNv, ← map_sub]
  calc
    ‖ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin 2)) 2
        (UnitAddTorus.periodicBoxMeasure 1 T) ℝ (fu - fv)‖ ≤
        Real.sqrt T * ‖fu - fv‖ := norm_toLp_periodicBoxMeasure_le T (fu - fv)
    _ ≤ Real.sqrt T * (K₀ * ‖h2ToContCLM T u - h2ToContCLM T v‖) :=
      mul_le_mul_of_nonneg_left hcont_le (Real.sqrt_nonneg T)
    _ = (Real.sqrt T * |mBody| * polygonForceFactor n α * (2 * α + 5) * rStar ^ (-(α + 2))) *
          ‖h2ToContCLM T u - h2ToContCLM T v‖ := by dsimp [K₀]; ring

/-- Uniform $C^0$-Lipschitz estimate with a strictly positive constant $C > 0$ on
`closedRadialSepSet T rStar`. -/
theorem exists_lipschitz_cont_nonlinearOpN {T : ℝ} [hT : Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n)
    (mBody : ℝ) {α rStar : ℝ} (hrStar : 0 < rStar) (hα : 0 ≤ α) :
    ∃ C > 0, ∀ u ∈ closedRadialSepSet T rStar, ∀ v ∈ closedRadialSepSet T rStar,
      ‖nonlinearOpN T n mBody α u - nonlinearOpN T n mBody α v‖ ≤
        C * ‖h2ToContCLM T u - h2ToContCLM T v‖ := by
  let C : ℝ := Real.sqrt T * (|mBody| + 1) * polygonForceFactor n α * (2 * α + 5) *
    rStar ^ (-(α + 2))
  have hC_pos : 0 < C := by
    have hT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT.out
    have hp_pos : 0 < polygonForceFactor n α := polygonForceFactor_pos hn α
    have ha_pos : 0 < 2 * α + 5 := by linarith
    have hr_pos : 0 < rStar ^ (-(α + 2)) := Real.rpow_pos_of_pos hrStar _
    positivity
  refine ⟨C, hC_pos,
    fun u hu v hv ↦ (norm_nonlinearOpN_sub_le_cont hn mBody hrStar hα hu hv).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hfac : 0 ≤ Real.sqrt T * polygonForceFactor n α * (2 * α + 5) * rStar ^ (-(α + 2)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg T) (polygonForceFactor_pos hn α).le)
      (by linarith)) (Real.rpow_nonneg hrStar.le _)
  dsimp [C]
  nlinarith

/-- `nonlinearOpN` is Lipschitz on `closedRadialSepSet T rStar` as a map
`PlanarH2Per T → PlanarL2Per T` for $n \ge 2$, $r_* > 0$, and $\alpha \ge 0$. -/
theorem lipschitzOnWith_nonlinearOpN {T : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n) (mBody : ℝ)
    {α rStar : ℝ} (hrStar : 0 < rStar) (hα : 0 ≤ α) :
    LipschitzOnWith
      (Real.toNNReal (Real.sqrt T * |mBody| * polygonForceFactor n α * (2 * α + 5) *
        rStar ^ (-(α + 2)) * ‖h2ToContCLM T‖))
      (nonlinearOpN T n mBody α) (closedRadialSepSet T rStar) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro u hu v hv
  have h1 := norm_nonlinearOpN_sub_le_cont hn mBody hrStar hα hu hv
  have h2 : ‖h2ToContCLM T u - h2ToContCLM T v‖ ≤ ‖h2ToContCLM T‖ * ‖u - v‖ := by
    rw [← map_sub]
    exact (h2ToContCLM T).le_opNorm (u - v)
  have hK : 0 ≤ Real.sqrt T * |mBody| * polygonForceFactor n α * (2 * α + 5) *
      rStar ^ (-(α + 2)) := by
    have hp : 0 ≤ polygonForceFactor n α := (polygonForceFactor_pos hn α).le
    have ha : 0 ≤ 2 * α + 5 := by linarith
    have hr : 0 ≤ rStar ^ (-(α + 2)) := Real.rpow_nonneg hrStar.le _
    positivity
  rw [Real.coe_toNNReal _ (mul_nonneg hK (norm_nonneg (h2ToContCLM T)))]
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 hK).trans_eq (mul_assoc _ _ _).symm)

/-- **Local Lipschitz estimate with homogeneous growth factor**: on any bounded radially separated
subset $\{u \in \mathrm{closedRadialSepSet}(T, r_*) : \|u\|_{H^2} \le R\}$ with $n \ge 2$,
$r_* > 0$, $R > 0$, and $\alpha > 0$, there exists $C > 0$ such that
$\|N(u) - N(v)\|_{L^2} \le C\,\|u - v\|_{C^0}\,
(\|u\|_{C^0}^{-\alpha - 1} + \|v\|_{C^0}^{-\alpha - 1})$. -/
theorem exists_growth_lipschitz_nonlinearOpN {T : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n)
    (mBody : ℝ) {α rStar R : ℝ} (hrStar : 0 < rStar) (hR : 0 < R) (hα : 0 < α) :
    ∃ C > 0,
      ∀ u ∈ {w ∈ closedRadialSepSet T rStar | ‖w‖ ≤ R},
      ∀ v ∈ {w ∈ closedRadialSepSet T rStar | ‖w‖ ≤ R},
        ‖nonlinearOpN T n mBody α u - nonlinearOpN T n mBody α v‖ ≤
          C * ‖h2ToContCLM T u - h2ToContCLM T v‖ *
            (‖h2ToContCLM T u‖ ^ (-α - 1) + ‖h2ToContCLM T v‖ ^ (-α - 1)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_lipschitz_cont_nonlinearOpN (T := T) hn mBody hrStar hα.le
  let M : ℝ := ‖h2ToContCLM T‖ * R + rStar
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg _) hR.le) hrStar
  let C : ℝ := C₀ * (M ^ (α + 1) / 2)
  have hC_pos : 0 < C := mul_pos hC₀_pos (half_pos (Real.rpow_pos_of_pos hM_pos (α + 1)))
  refine ⟨C, hC_pos, ?_⟩
  rintro u ⟨hu_sep, hu_R⟩ v ⟨hv_sep, hv_R⟩
  have hnorm_pos_le : ∀ w : PlanarH2Per T, w ∈ closedRadialSepSet T rStar → ‖w‖ ≤ R →
      M ^ (-α - 1) ≤ ‖h2ToContCLM T w‖ ^ (-α - 1) := by
    intro w hw_sep hw_R
    have hw_pos : 0 < ‖h2ToContCLM T w‖ :=
      lt_of_lt_of_le hrStar
        ((hw_sep 0).trans (ContinuousMap.norm_coe_le_norm (h2ToContCLM T w) 0))
    have hw_le_M : ‖h2ToContCLM T w‖ ≤ M := by
      have h1 : ‖h2ToContCLM T w‖ ≤ ‖h2ToContCLM T‖ * R :=
        ((h2ToContCLM T).le_opNorm w).trans (mul_le_mul_of_nonneg_left hw_R (norm_nonneg _))
      dsimp [M]; linarith
    exact Real.rpow_le_rpow_of_nonpos hw_pos hw_le_M (by linarith)
  have hsum_ge : 2 * M ^ (-α - 1) ≤
      ‖h2ToContCLM T u‖ ^ (-α - 1) + ‖h2ToContCLM T v‖ ^ (-α - 1) := by
    linarith [hnorm_pos_le u hu_sep hu_R, hnorm_pos_le v hv_sep hv_R]
  have hprod_one : (M ^ (α + 1) / 2) * (2 * M ^ (-α - 1)) = 1 := by
    calc
      (M ^ (α + 1) / 2) * (2 * M ^ (-α - 1)) = M ^ (α + 1) * M ^ (-α - 1) := by ring
      _ = M ^ (α + 1 + (-α - 1)) := (Real.rpow_add hM_pos _ _).symm
      _ = 1 := by rw [show α + 1 + (-α - 1) = 0 by ring, Real.rpow_zero]
  have hone_le : 1 ≤ (M ^ (α + 1) / 2) *
      (‖h2ToContCLM T u‖ ^ (-α - 1) + ‖h2ToContCLM T v‖ ^ (-α - 1)) := by
    calc
      (1 : ℝ) = (M ^ (α + 1) / 2) * (2 * M ^ (-α - 1)) := hprod_one.symm
      _ ≤ (M ^ (α + 1) / 2) *
            (‖h2ToContCLM T u‖ ^ (-α - 1) + ‖h2ToContCLM T v‖ ^ (-α - 1)) :=
        mul_le_mul_of_nonneg_left hsum_ge
          (half_pos (Real.rpow_pos_of_pos hM_pos (α + 1))).le
  calc
    ‖nonlinearOpN T n mBody α u - nonlinearOpN T n mBody α v‖ ≤
        C₀ * ‖h2ToContCLM T u - h2ToContCLM T v‖ := hC₀ u hu_sep v hv_sep
    _ = (C₀ * ‖h2ToContCLM T u - h2ToContCLM T v‖) * 1 := (mul_one _).symm
    _ ≤ (C₀ * ‖h2ToContCLM T u - h2ToContCLM T v‖) *
          ((M ^ (α + 1) / 2) *
            (‖h2ToContCLM T u‖ ^ (-α - 1) + ‖h2ToContCLM T v‖ ^ (-α - 1))) :=
      mul_le_mul_of_nonneg_left hone_le (mul_nonneg hC₀_pos.le (norm_nonneg _))
    _ = C * ‖h2ToContCLM T u - h2ToContCLM T v‖ *
          (‖h2ToContCLM T u‖ ^ (-α - 1) + ‖h2ToContCLM T v‖ ^ (-α - 1)) := by
      dsimp [C]; ring

/-- Bounded-set version of `exists_growth_lipschitz_nonlinearOpN` for any bounded subset
$B \subseteq \mathrm{closedRadialSepSet}(T, r_*)$. -/
theorem exists_growth_lipschitz_nonlinearOpN_of_isBounded {T : ℝ} [Fact (0 < T)] {n : ℕ}
    (hn : 2 ≤ n) (mBody : ℝ) {α rStar : ℝ} (hrStar : 0 < rStar) (hα : 0 < α)
    {B : Set (PlanarH2Per T)} (hbdd : Bornology.IsBounded B)
    (hB : B ⊆ closedRadialSepSet T rStar) :
    ∃ C > 0, ∀ u ∈ B, ∀ v ∈ B,
      ‖nonlinearOpN T n mBody α u - nonlinearOpN T n mBody α v‖ ≤
        C * ‖h2ToContCLM T u - h2ToContCLM T v‖ *
          (‖h2ToContCLM T u‖ ^ (-α - 1) + ‖h2ToContCLM T v‖ ^ (-α - 1)) := by
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall 0
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  obtain ⟨C, hC_pos, hC⟩ := exists_growth_lipschitz_nonlinearOpN (T := T) hn mBody hrStar hR hα
  refine ⟨C, hC_pos, fun u hu v hv ↦ hC u ⟨hB hu, ?_⟩ v ⟨hB hv, ?_⟩⟩
  · have hu0 := hR₀ hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu0
    exact hu0.trans (le_max_left R₀ 1)
  · have hv0 := hR₀ hv
    rw [Metric.mem_closedBall, dist_zero_right] at hv0
    exact hv0.trans (le_max_left R₀ 1)

private theorem continuousOn_contNemytskii (T : ℝ) [hT : Fact (0 < T)] (n : ℕ) (mBody α : ℝ) :
    ContinuousOn (contNemytskii T n mBody α)
      {f : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2)) | ∀ x, f x ≠ 0} := by
  have hopen : IsOpen {f : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2)) | ∀ x, f x ≠ 0} := by
    refine isOpen_iff_mem_nhds.mpr fun f hf ↦ ?_
    obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (continuous_norm.comp f.continuous).continuousOn
    have hδ_pos : 0 < ‖f x₀‖ := norm_pos_iff.mpr (hf x₀)
    rw [Metric.mem_nhds_iff]
    refine ⟨‖f x₀‖ / 2, half_pos hδ_pos, fun g hg x heq ↦ ?_⟩
    have hmin : ‖f x₀‖ ≤ ‖f x‖ := hx₀ (Set.mem_univ x)
    have hdist : ‖f x‖ < ‖f x₀‖ / 2 := by
      simpa [dist_eq_norm, heq] using (ContinuousMap.dist_apply_le_dist x).trans_lt hg
    linarith
  intro f₀ hf₀
  refine (continuousWithinAt_iff_continuousAt (hopen.mem_nhds hf₀)).mpr ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_norm.comp f₀.continuous).continuousOn
  let δ0 : ℝ := ‖f₀ x₀‖
  have hδ0_pos : 0 < δ0 := norm_pos_iff.mpr (hf₀ x₀)
  have hδ0_le : ∀ x, δ0 ≤ ‖f₀ x‖ := fun x ↦ hx₀ (Set.mem_univ x)
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall 0 (‖f₀‖ + δ0 / 2) \ Metric.ball 0 (δ0 / 2)
  have hK_comp : IsCompact K := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have hK_sub : K ⊆ {v | v ≠ 0} := fun v hv heq ↦ by
    have hmem : v ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (δ0 / 2) := hv.2
    rw [heq, Metric.mem_ball, dist_self] at hmem
    exact hmem (half_pos hδ0_pos)
  have huc : UniformContinuousOn (dihedralPointwiseForce n mBody α) K :=
    hK_comp.uniformContinuousOn_of_continuous
      ((contDiffOn_dihedralPointwiseForce n mBody α).continuousOn.mono hK_sub)
  let ε' : ℝ := ε / Real.sqrt T
  have hTpos : 0 < T := hT.out
  have hε' : 0 < ε' := div_pos hε (Real.sqrt_pos.mpr hTpos)
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε' hε'
  refine ⟨min (δ0 / 2) η, lt_min (half_pos hδ0_pos) hη, fun f hf_dist ↦ ?_⟩
  have hdist_pt (x : UnitAddTorus (Fin 1)) : ‖f x - f₀ x‖ < min (δ0 / 2) η := by
    simpa [dist_eq_norm] using (ContinuousMap.dist_apply_le_dist x).trans_lt hf_dist
  have hf_ne : ∀ x, f x ≠ 0 := fun x heq ↦ by
    have hle := hδ0_le x
    have hpt := (hdist_pt x).le.trans (min_le_left (δ0 / 2) η)
    rw [heq, zero_sub, norm_neg] at hpt
    linarith
  have hf_K (x : UnitAddTorus (Fin 1)) : f x ∈ K := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖f x‖ ≤ ‖f₀ x‖ + ‖f x - f₀ x‖ := by
        simpa [sub_add_cancel] using norm_add_le (f₀ x) (f x - f₀ x)
      linarith [ContinuousMap.norm_coe_le_norm f₀ x,
        (hdist_pt x).le.trans (min_le_left (δ0 / 2) η)]
    · rw [Metric.mem_ball, dist_zero_right, not_lt]
      have h1 : ‖f₀ x‖ ≤ ‖f x‖ + ‖f x - f₀ x‖ := by
        simpa [sub_add_cancel, norm_sub_rev] using norm_add_le (f x) (f₀ x - f x)
      linarith [hδ0_le x, (hdist_pt x).le.trans (min_le_left (δ0 / 2) η)]
  have hf0_K (x : UnitAddTorus (Fin 1)) : f₀ x ∈ K :=
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]
        exact (ContinuousMap.norm_coe_le_norm f₀ x).trans
          (le_add_of_nonneg_right (half_pos hδ0_pos).le),
     by rw [Metric.mem_ball, dist_zero_right, not_lt]
        exact (half_le_self hδ0_pos.le).trans (hδ0_le x)⟩
  let g : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun x ↦ dihedralPointwiseForce n mBody α (f x),
      (contDiffOn_dihedralPointwiseForce n mBody α).continuousOn.comp_continuous f.continuous
        hf_ne⟩
  let g₀ : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun x ↦ dihedralPointwiseForce n mBody α (f₀ x),
      (contDiffOn_dihedralPointwiseForce n mBody α).continuousOn.comp_continuous f₀.continuous
        hf₀⟩
  have hnorm_C : ‖g - g₀‖ < ε' := by
    rw [ContinuousMap.norm_lt_iff _ hε']
    intro x
    exact hη_uc (f x) (hf_K x) (f₀ x) (hf0_K x) ((hdist_pt x).trans_le (min_le_right _ _))
  rw [dist_eq_norm, contNemytskii_of_ne_zero T n mBody α hf_ne,
    contNemytskii_of_ne_zero T n mBody α hf₀, ← map_sub]
  calc
    ‖ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin 2)) 2
        (UnitAddTorus.periodicBoxMeasure 1 T) ℝ (g - g₀)‖ ≤
        Real.sqrt T * ‖g - g₀‖ := norm_toLp_periodicBoxMeasure_le T (g - g₀)
    _ < Real.sqrt T * ε' := mul_lt_mul_of_pos_left hnorm_C (Real.sqrt_pos.mpr hTpos)
    _ = ε := by dsimp [ε']; rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hTpos).ne']

/-- **Complete continuity of `nonlinearOpN` on bounded radially separated sets**: for $n \ge 2$,
$r_* > 0$, and any bounded subset $B \subseteq \mathrm{closedRadialSepSet}(T, r_*)$ of
`PlanarH2Per T`, the closure $\overline{N(B)}$ is compact in `PlanarL2Per T`. -/
theorem isCompact_closure_image_nonlinearOpN {T : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n)
    (mBody α : ℝ) {rStar : ℝ} (hrStar : 0 < rStar) {B : Set (PlanarH2Per T)}
    (hbdd : Bornology.IsBounded B) (hB : B ⊆ closedRadialSepSet T rStar) :
    IsCompact (closure (nonlinearOpN T n mBody α '' B)) := by
  let KC : Set C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2)) :=
    closure (h2ToContCLM T '' B)
  have hKC_comp : IsCompact KC :=
    (isCompactOperator_h2ToContCLM T :
      IsCompactOperator (h2ToContCLM T).toLinearMap).isCompact_closure_image_of_bounded hbdd
  have hKC_sep : KC ⊆ {f | ∀ x, rStar ≤ ‖f x‖} :=
    (isClosed_contRadialSepSet rStar).closure_subset_iff.mpr (by
      rintro _ ⟨u, hu, rfl⟩ x
      exact hB hu x)
  have hKC_ne : KC ⊆ {f | ∀ x, f x ≠ 0} := fun f hf x ↦
    norm_pos_iff.mp (lt_of_lt_of_le hrStar (hKC_sep hf x))
  have hcomp_img : IsCompact (contNemytskii T n mBody α '' KC) :=
    hKC_comp.image_of_continuousOn ((continuousOn_contNemytskii T n mBody α).mono hKC_ne)
  have hsub : nonlinearOpN T n mBody α '' B ⊆ contNemytskii T n mBody α '' KC := by
    rintro _ ⟨u, hu, rfl⟩
    have hne := h2ToContCLM_ne_zero_of_mem_closedRadialSepSet hrStar (hB hu)
    rw [nonlinearOpN_eq_contNemytskii hn mBody α hne]
    exact ⟨h2ToContCLM T u, subset_closure ⟨u, hu, rfl⟩, rfl⟩
  exact hcomp_img.of_isClosed_subset isClosed_closure
    (hcomp_img.isClosed.closure_subset_iff.mpr hsub)

/-! ### 4. Source Discrepancy Counterexamples -/

private theorem mem_literalDihedralH2Subspace_iff_dihedral (T : ℝ) [Fact (0 < T)] {n : ℕ}
    (hn : 1 ≤ n) (u : PlanarH2Per T) :
    u ∈ literalDihedralH2Subspace T n ↔ u ∈ dihedralH2Subspace T 1 n := by
  rw [mem_literalDihedralH2Subspace_fourier_modes T hn,
    mem_dihedralH2Subspace_iff_fourier T hn]
  simp

/-- Origin-crossing trajectory in `literalDihedralH2Subspace T 3`: the mode difference
$u = e^{i\omega t} - e^{-2i\omega t}$ belongs to $X_{D_3}$, has strictly positive
$H^1_{\mathrm{per}}$ norm, and crosses the origin at $t = 0$ (producing a simultaneous 3-body
collision across arbitrarily large $H^1_{\mathrm{per}}$ norms under positive rescaling). -/
theorem origin_crossing_in_literalDihedralH2Subspace (T : ℝ) [hT : Fact (0 < T)] :
    let u : PlanarH2Per T := harmonicModeH2 T 1 1 - harmonicModeH2 T (-2) 1
    u ∈ literalDihedralH2Subspace T 3 ∧
      0 < ‖toH1CLM T u‖ ∧
      evalH2 u 0 = 0 ∧
      (∀ i : Fin 3, dihedralBodyConfig 3 (evalH2 u) i 0 = 0) ∧
      ∀ ρ : ℝ, ∃ v ∈ literalDihedralH2Subspace T 3,
        ρ < ‖toH1CLM T v‖ ∧ evalH2 v 0 = 0 ∧
          ∀ i : Fin 3, dihedralBodyConfig 3 (evalH2 v) i 0 = 0 := by
  intro u
  have hm1 : harmonicModeH2 T 1 1 ∈ literalDihedralH2Subspace T 3 := by
    rw [mem_literalDihedralH2Subspace_iff_dihedral T (by decide)]
    simpa using harmonicModeH2_mem_dihedralH2Subspace T (W := 1) (n := 3) (by decide) 0 1
  have hm2 : harmonicModeH2 T (-2) 1 ∈ literalDihedralH2Subspace T 3 := by
    rw [mem_literalDihedralH2Subspace_iff_dihedral T (by decide)]
    simpa using harmonicModeH2_mem_dihedralH2Subspace T (W := 1) (n := 3) (by decide) (-1) 1
  have hu_mem : u ∈ literalDihedralH2Subspace T 3 := Submodule.sub_mem _ hm1 hm2
  have heval0 : evalH2 u 0 = 0 := by
    rw [evalH2_sub, evalH2_harmonicModeH2, evalH2_harmonicModeH2]
    simp
  have hcoll0 : ∀ i : Fin 3, dihedralBodyConfig 3 (evalH2 u) i 0 = 0 := fun i ↦ by
    rw [dihedralBodyConfig_apply, heval0, map_zero]
  have hH1_pos : 0 < ‖toH1CLM T u‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have heval_half0 : evalH2 u (T / 2) = 0 := by
      rw [evalH2_eq_evalH1_toH1CLM, h0, evalH1_def, map_zero]; rfl
    have heval_half_x : evalH2 u (T / 2) 0 = -2 := by
      rw [evalH2_sub, evalH2_harmonicModeH2, evalH2_harmonicModeH2, one_smul, one_smul,
        PiLp.sub_apply, polarUnitVec_apply_zero, polarUnitVec_apply_zero]
      have harg1 : 2 * Real.pi * ((1 : ℤ) : ℝ) / T * (T / 2) = Real.pi := by
        push_cast; field_simp [hT.out.ne']
      have harg2 : 2 * Real.pi * ((-2 : ℤ) : ℝ) / T * (T / 2) = -(2 * Real.pi) := by
        push_cast; field_simp [hT.out.ne']
      rw [harg1, harg2, Real.cos_pi, Real.cos_neg, Real.cos_two_pi]
      norm_num
    rw [heval_half0, PiLp.zero_apply] at heval_half_x
    norm_num at heval_half_x
  refine ⟨hu_mem, hH1_pos, heval0, hcoll0, fun ρ ↦ ?_⟩
  let c : ℝ := (max ρ 0 + 1) / ‖toH1CLM T u‖
  have hc_pos : 0 < c := div_pos (by positivity) hH1_pos
  refine ⟨c • u, Submodule.smul_mem _ c hu_mem, ?_, ?_, ?_⟩
  · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    dsimp [c]
    rw [div_mul_cancel₀ _ hH1_pos.ne']
    linarith [le_max_left ρ 0]
  · rw [evalH2_smul, heval0, smul_zero]
  · intro i
    rw [dihedralBodyConfig_apply, evalH2_smul, heval0, smul_zero, map_zero]

/-- Specialization of `origin_crossing_in_literalDihedralH2Subspace` to $T = 2\pi$. -/
theorem origin_crossing_in_literalDihedralH2Subspace_two_pi :
    let hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let u : PlanarH2Per (2 * Real.pi) :=
      @harmonicModeH2 (2 * Real.pi) hT 1 1 - @harmonicModeH2 (2 * Real.pi) hT (-2) 1
    u ∈ @literalDihedralH2Subspace (2 * Real.pi) hT 3 ∧
      0 < ‖@toH1CLM (2 * Real.pi) hT u‖ ∧
      @evalH2 (2 * Real.pi) hT u 0 = 0 ∧
      ∀ i : Fin 3, dihedralBodyConfig 3 (@evalH2 (2 * Real.pi) hT u) i 0 = 0 := by
  let hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have h := @origin_crossing_in_literalDihedralH2Subspace (2 * Real.pi) hT
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Pointwise degree-$-(\alpha + 1)$ positive-scalar homogeneity of `dihedralPointwiseForce`. -/
theorem dihedralPointwiseForce_smul_pos (n : ℕ) (mBody α : ℝ) {c : ℝ} (hc : 0 < c)
    (v : EuclideanSpace ℝ (Fin 2)) :
    dihedralPointwiseForce n mBody α (c • v) =
      (c ^ (-(α + 1))) • dihedralPointwiseForce n mBody α v := by
  have hexp : c ^ (-(α + 2)) * c = c ^ (-(α + 1)) := by
    rw [rpow_mul_self_eq hc]; congr 1; ring
  rw [dihedralPointwiseForce_eq_radial, dihedralPointwiseForce_eq_radial, norm_smul,
    Real.norm_eq_abs, abs_of_pos hc, Real.mul_rpow hc.le (norm_nonneg v), smul_smul, smul_smul]
  congr 1
  linear_combination (mBody * polygonForceFactor n α * ‖v‖ ^ (-(α + 2))) * hexp

/-- Positive-scalar homogeneity $N(c u) = c^{-(\alpha + 1)} N(u)$ for $c > 0$, $n \ge 2$, and any
origin-avoiding $u \in H^2_{\mathrm{per}}$. -/
theorem nonlinearOpN_smul_pos {T : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n) (mBody α : ℝ)
    {c : ℝ} (hc : 0 < c) {u : PlanarH2Per T} (hne : ∀ x, h2ToContCLM T u x ≠ 0) :
    nonlinearOpN T n mBody α (c • u) =
      (c ^ (-(α + 1))) • nonlinearOpN T n mBody α u := by
  have hne_c : ∀ x, h2ToContCLM T (c • u) x ≠ 0 := fun x ↦ by
    rw [map_smul, ContinuousMap.coe_smul, Pi.smul_apply]
    exact smul_ne_zero hc.ne' (hne x)
  apply Lp.ext
  filter_upwards [coeFn_nonlinearOpN_ae hn mBody α hne_c,
    Lp.coeFn_smul (c ^ (-(α + 1))) (nonlinearOpN T n mBody α u),
    coeFn_nonlinearOpN_ae hn mBody α hne] with x hx1 hx2 hx3
  rw [hx1, map_smul, ContinuousMap.coe_smul, Pi.smul_apply,
    dihedralPointwiseForce_smul_pos n mBody α hc, hx2, Pi.smul_apply, hx3]

/-- Singular small-amplitude blow-up along circular modes in $X_{D_n}$: for $n \ge 3$,
$m_{\mathrm{body}} > 0$, $\alpha > 0$, and $u = e^{i\omega t} \in X_{D_n}$, as $c \to 0^+$,
$\|c u\|_{H^1} \to 0$ whereas $\|N(c u)\|_{L^2} \to +\infty$. -/
theorem tendsto_norm_nonlinearOpN_smul_atTop {T : ℝ} [hT : Fact (0 < T)] {n : ℕ} (hn : 3 ≤ n)
    {mBody α : ℝ} (hm : 0 < mBody) (hα : 0 < α) :
    let u : PlanarH2Per T := harmonicModeH2 T 1 1
    u ∈ literalDihedralH2Subspace T n ∧
      Tendsto (fun c : ℝ ↦ ‖toH1CLM T (c • u)‖) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun c : ℝ ↦ ‖nonlinearOpN T n mBody α (c • u)‖) (𝓝[>] 0) atTop := by
  intro u
  have hu_mem : u ∈ literalDihedralH2Subspace T n := by
    rw [mem_literalDihedralH2Subspace_iff_dihedral T (by omega)]
    simpa [u] using harmonicModeH2_mem_dihedralH2Subspace T (W := 1) (n := n) (by omega) 0 1
  have hne : ∀ x, h2ToContCLM T u x ≠ 0 := fun x ↦ by
    have hnrm := norm_h2ToContCLM_harmonicModeH2 T 1 1 x
    rw [abs_one] at hnrm
    exact norm_pos_iff.mp (by rw [hnrm]; exact zero_lt_one)
  have hL2_pos : 0 < ‖toL2CLM T u‖ := by
    have hsq : ‖toL2CLM T u‖ ^ 2 = T := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun x ↦ ⟪(toL2CLM T u) x, (toL2CLM T u) x⟫_ℝ) =ᵐ[
          UnitAddTorus.periodicBoxMeasure 1 T] fun _ ↦ (1 : ℝ) := by
        filter_upwards [coeFn_toL2CLM_ae_eq_h2ToContCLM T u] with x hx
        rw [hx, real_inner_self_eq_norm_sq, norm_h2ToContCLM_harmonicModeH2, abs_one, one_pow]
      rw [integral_congr_ae hae, integral_const, measureReal_univ_periodicBoxMeasure T,
        smul_eq_mul, mul_one]
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    exact hT.out.ne hsq
  have hNu_pos : 0 < ‖nonlinearOpN T n mBody α u‖ := by
    have hNu : nonlinearOpN T n mBody α u =
        (mBody * polygonForceFactor n α) • toL2CLM T u := by
      have h := nonlinearOpN_harmonicModeH2 T (by omega : 2 ≤ n) mBody α 1 zero_lt_one
      rwa [Real.one_rpow, mul_one] at h
    rw [hNu, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos hm (polygonForceFactor_pos (by omega) α))]
    exact mul_pos (mul_pos hm (polygonForceFactor_pos (by omega) α)) hL2_pos
  have htend_H1 : Tendsto (fun c : ℝ ↦ ‖toH1CLM T (c • u)‖) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun c : ℝ ↦ ‖toH1CLM T (c • u)‖ :=
      continuous_norm.comp ((toH1CLM T).continuous.comp (continuous_id.smul continuous_const))
    have ht0 : Tendsto (fun c : ℝ ↦ ‖toH1CLM T (c • u)‖) (𝓝 0) (𝓝 0) := by
      simpa [zero_smul] using hcont.tendsto 0
    exact tendsto_nhdsWithin_of_tendsto_nhds ht0
  have htend_N : Tendsto (fun c : ℝ ↦ ‖nonlinearOpN T n mBody α (c • u)‖) (𝓝[>] 0) atTop := by
    have hrpow : Tendsto (fun c : ℝ ↦ c ^ (-(α + 1))) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (by linarith)
    have hmul : Tendsto (fun c : ℝ ↦ ‖nonlinearOpN T n mBody α u‖ * c ^ (-(α + 1)))
        (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop hNu_pos hrpow
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    rw [nonlinearOpN_smul_pos (by omega) mBody α hc hne, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hc _), mul_comm]
  exact ⟨hu_mem, htend_H1, htend_N⟩

/-- Sign incompatibility of $L u = -N(u)$: for $n \ge 2$, $m_{\mathrm{body}} > 0$, and any
origin-avoiding trajectory $u \in H^2_{\mathrm{per}}([0, T]; \mathbb{R}^2)$,
`linearOpL T Ω u ≠ -nonlinearOpN T n mBody α u`. -/
theorem no_collisionFree_solution_of_neg_nonlinearOpN {T Ω : ℝ} [Fact (0 < T)] {n : ℕ}
    (hn : 2 ≤ n) {mBody : ℝ} (hm : 0 < mBody) (α : ℝ) {u : PlanarH2Per T}
    (hne : ∀ x, h2ToContCLM T u x ≠ 0) :
    linearOpL T Ω u ≠ -nonlinearOpN T n mBody α u := by
  intro heq
  have hL_nonneg : 0 ≤ ⟪linearOpL T Ω u, toL2CLM T u⟫_ℝ := by
    rw [inner_linearOpL_self]
    exact sq_nonneg _
  have hN_pos : 0 < ⟪nonlinearOpN T n mBody α u, toL2CLM T u⟫_ℝ :=
    inner_nonlinearOpN_toL2CLM_pos hn hm α hne
  rw [heq, inner_neg_left] at hL_nonneg
  linarith

end Papers.arxiv_2511_14170
