module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
   formalization) from: Marijan Marković, "A condition equivalent to the Hölder
   continuity of harmonic functions on unbounded Lipschitz domains",
   arXiv:2507.14511 (v1, 2025-07-19), https://arxiv.org/abs/2507.14511v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2507_14511/README.md. -/

public import PaperLib.Analysis.Harmonic.GradientDistance
public import Papers.arxiv_2507_14511.Epigraph

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-!
# Harmonic Schwarz Estimates, Line Derivatives, Part I Constant Analysis, and Planar Isometry

This module specializes the multidimensional harmonic Schwarz lemma and interior
gradient-to-boundary-distance bounds to `EuclideanSpace ℝ (Fin N)`, provides directional,
vertical-shift, and second-order derivative identities along epigraph lines, analyzes the exact
Part I quadratic parameter $\gamma \in (0, 1)$, and establishes the planar linear isometric
equivalence between `ℂ` and `EuclideanSpace ℝ (Fin 2)` (`arXiv:2507.14511v1`).

## Main declarations

* `Papers.arxiv_2507_14511.schwarz_harmonic_ball`,
  `Papers.arxiv_2507_14511.schwarz_harmonic_ball_measure_ratio`,
  `Papers.arxiv_2507_14511.schwarz_harmonic_ball_fderiv`: multidimensional harmonic Schwarz
  lemma on the open unit ball of `EuclideanSpace ℝ (Fin N)` in gradient, measure-ratio, and
  operator-norm forms.
* `Papers.arxiv_2507_14511.harmonic_fderiv_distance_bound`,
  `Papers.arxiv_2507_14511.harmonic_gradient_distance_bound_of_le`,
  `Papers.arxiv_2507_14511.harmonic_gradient_distance_bound`,
  `Papers.arxiv_2507_14511.harmonic_directional_deriv_distance_bound_of_le`,
  `Papers.arxiv_2507_14511.harmonic_directional_deriv_distance_bound`,
  `Papers.arxiv_2507_14511.harmonic_directional_deriv_distance_bound_unit_of_le`,
  `Papers.arxiv_2507_14511.harmonic_lineDeriv_distance_bound`,
  `Papers.arxiv_2507_14511.harmonic_lineDeriv_distance_bound_of_le`,
  `Papers.arxiv_2507_14511.harmonic_partial_deriv_distance_bound`,
  `Papers.arxiv_2507_14511.harmonic_partial_deriv_distance_bound_of_le`: interior derivative and
  gradient bounds on arbitrary open sets $D \subseteq \mathbb{R}^N$, handling both nonempty
  frontiers and $D = \mathbb{R}^N$ ($\partial D = \emptyset$).
* `Papers.arxiv_2507_14511.tendsto_norm_fderiv_infDist_frontier_of_isOpen`,
  `Papers.arxiv_2507_14511.tendsto_norm_gradient_infDist_frontier_of_isOpen`,
  `Papers.arxiv_2507_14511.tendsto_norm_gradient_infDist_frontier_of_isOpen_of_bddAbove`,
  `Papers.arxiv_2507_14511.tendsto_abs_directional_deriv_infDist_frontier_of_isOpen`: asymptotic
  decay of Fr\'echet derivatives, gradients, and directional derivatives as
  $\mathrm{dist}(x, \partial D) \to \infty$ inside $D$.
* `Papers.arxiv_2507_14511.hasDerivAt_comp_verticalShift`,
  `Papers.arxiv_2507_14511.deriv_comp_verticalShift`,
  `Papers.arxiv_2507_14511.hasDerivAt_comp_epigraphPoint`,
  `Papers.arxiv_2507_14511.deriv_comp_epigraphPoint`,
  `Papers.arxiv_2507_14511.iteratedDeriv_two_comp_epigraphPoint`,
  `Papers.arxiv_2507_14511.contDiffOn_harmonic_comp_epigraphPoint`,
  `Papers.arxiv_2507_14511.fderiv_apply_comm_of_harmonicAt`,
  `Papers.arxiv_2507_14511.harmonicAt_comp_verticalShift_iff`,
  `Papers.arxiv_2507_14511.harmonicOnNhd_verticalShift_of_mem_strictEpigraph`,
  `Papers.arxiv_2507_14511.fderiv_comp_verticalShift_fst`,
  `Papers.arxiv_2507_14511.hasDerivAt_fderiv_comp_verticalShift`: first- and second-order
  vertical line-derivative identities, mixed-derivative symmetry, and vertical-translation
  invariance for harmonic maps.
* `Papers.arxiv_2507_14511.partOneGamma`, `Papers.arxiv_2507_14511.partOneGamma_def`,
  `Papers.arxiv_2507_14511.partOneGamma_pos`, `Papers.arxiv_2507_14511.partOneGamma_lt_one`,
  `Papers.arxiv_2507_14511.partOneGamma_mem_Ioo`, `Papers.arxiv_2507_14511.partOneGamma_eq`,
  `Papers.arxiv_2507_14511.partOneGamma_unique`,
  `Papers.arxiv_2507_14511.two_div_partOneGamma_eq`,
  `Papers.arxiv_2507_14511.two_div_partOneGamma_lt_add`,
  `Papers.arxiv_2507_14511.two_div_partOneGamma_le_add`,
  `Papers.arxiv_2507_14511.two_div_partOneGamma_le`,
  `Papers.arxiv_2507_14511.partOne_two_div_gamma_gt_seven_mul`,
  `Papers.arxiv_2507_14511.partOne_two_div_gamma_gt_seven_mul_of_eq`,
  `Papers.arxiv_2507_14511.exists_partOne_gamma_one_dim_counterexample`,
  `Papers.arxiv_2507_14511.forall_partOne_gamma_one_dim_gt_seven_mul`: unique root
  $\gamma \in (0, 1)$ of $2\gamma K_N / (1 - \gamma)^2 = 1/2$, valid upper bounds for $2/\gamma$,
  and counterexamples to $2/\gamma \le 7 K_N$.
* `Papers.arxiv_2507_14511.complexEquivEuclideanTwo`,
  `Papers.arxiv_2507_14511.complexEquivEuclideanTwo_def`,
  `Papers.arxiv_2507_14511.complexEquivEuclideanTwo_apply_zero`,
  `Papers.arxiv_2507_14511.complexEquivEuclideanTwo_apply_one`,
  `Papers.arxiv_2507_14511.complexEquivEuclideanTwo_symm_apply`,
  `Papers.arxiv_2507_14511.complexEquivEuclideanTwo_symm_re`,
  `Papers.arxiv_2507_14511.complexEquivEuclideanTwo_symm_im`,
  `Papers.arxiv_2507_14511.complexEquivEuclideanTwo_epigraphProj`,
  `Papers.arxiv_2507_14511.complexEquivEuclideanTwo_epigraphLast`,
  `Papers.arxiv_2507_14511.complexEquivEuclideanTwo_apply_eq_epigraphPoint`,
  `Papers.arxiv_2507_14511.mem_strictEpigraph_zero_iff_im_pos`: linear isometric equivalence
  between $\mathbb{C}$ and `EuclideanSpace ℝ (Fin 2)` and its epigraph coordinate API.

## Source correspondence

Corresponds to `Harmonic_on_Epigraph.tex` (`arXiv:2507.14511v1`):

* Section 2, Proposition 2.1:
  `Papers.arxiv_2507_14511.schwarz_harmonic_ball`,
  `Papers.arxiv_2507_14511.schwarz_harmonic_ball_measure_ratio`, and
  `Papers.arxiv_2507_14511.schwarz_harmonic_ball_fderiv`.
* Section 2, Lemma 2.2:
  `Papers.arxiv_2507_14511.harmonic_fderiv_distance_bound`,
  `Papers.arxiv_2507_14511.harmonic_gradient_distance_bound`,
  `Papers.arxiv_2507_14511.harmonic_gradient_distance_bound_of_le`,
  `Papers.arxiv_2507_14511.harmonic_directional_deriv_distance_bound`,
  `Papers.arxiv_2507_14511.harmonic_lineDeriv_distance_bound`,
  `Papers.arxiv_2507_14511.harmonic_partial_deriv_distance_bound`,
  `Papers.arxiv_2507_14511.tendsto_norm_fderiv_infDist_frontier_of_isOpen`,
  `Papers.arxiv_2507_14511.tendsto_norm_gradient_infDist_frontier_of_isOpen`, and
  `Papers.arxiv_2507_14511.tendsto_abs_directional_deriv_infDist_frontier_of_isOpen`.
* Section 2, Proof of Theorem 1.1, Part I (`Harmonic_on_Epigraph.tex`, lines 374--381):
  `Papers.arxiv_2507_14511.partOneGamma`, `Papers.arxiv_2507_14511.partOneGamma_eq`,
  `Papers.arxiv_2507_14511.partOneGamma_unique`,
  `Papers.arxiv_2507_14511.two_div_partOneGamma_le`,
  `Papers.arxiv_2507_14511.partOne_two_div_gamma_gt_seven_mul`, and
  `Papers.arxiv_2507_14511.exists_partOne_gamma_one_dim_counterexample`.
* Abstract and Section 2, Proof of Theorem 1.1, Parts I--II (derivative/shift infrastructure and
  planar identification): `Papers.arxiv_2507_14511.iteratedDeriv_two_comp_epigraphPoint`,
  `Papers.arxiv_2507_14511.contDiffOn_harmonic_comp_epigraphPoint`,
  `Papers.arxiv_2507_14511.fderiv_apply_comm_of_harmonicAt`,
  `Papers.arxiv_2507_14511.harmonicOnNhd_verticalShift_of_mem_strictEpigraph`, and
  `Papers.arxiv_2507_14511.complexEquivEuclideanTwo`.

## Formalization Notes

In `Harmonic_on_Epigraph.tex` (`arXiv:2507.14511v1`, Section 2, Proof of Theorem 1.1, Part I,
lines 374--381), the unique root $\gamma \in (0, 1)$ of $\frac{2\gamma K_N}{(1-\gamma)^2} =
\frac{1}{2}$ is $\gamma = 1 + 2 K_N - 2\sqrt{K_N(K_N + 1)}$, and it is claimed that
$\frac{2}{\gamma} \le 7 K_N$ (setting $C_1 = 7 K_N C$). However, for every $N \ge 1$ ($K_N \ge 1$),
$\frac{2}{\gamma} = 2 + 4 K_N + 4\sqrt{K_N(K_N + 1)} > 8 K_N + 2 > 7 K_N$
(`Papers.arxiv_2507_14511.partOne_two_div_gamma_gt_seven_mul`), with concrete $1$-dimensional
witness $K_1 = 1$, $\gamma = 3 - 2\sqrt{2}$, $\frac{2}{\gamma} = 6 + 4\sqrt{2} > 7$
(`Papers.arxiv_2507_14511.exists_partOne_gamma_one_dim_counterexample`). The sharp linear upper
bounds $\frac{2}{\gamma} < 8 K_N + 4 \le 12 K_N$ hold for all $N \ge 1$
(`Papers.arxiv_2507_14511.two_div_partOneGamma_lt_add`,
`Papers.arxiv_2507_14511.two_div_partOneGamma_le`).
-/

public section

namespace Papers.arxiv_2507_14511

open Filter MeasureTheory Metric Real Set InnerProductSpace
open scoped Gradient Topology

/-! ### 1. Harmonic Schwarz Lemma on the Unit Ball -/

section UnitBallSchwarz

/-- **Harmonic Schwarz lemma on the unit ball (gradient form)**: if $U$ is real-valued and
harmonic on the open unit ball of $\mathbb{R}^N$ with $|U(x)| \le 1$ there, then
$\|\nabla U(0)\| \le K_N$. -/
theorem schwarz_harmonic_ball {N : ℕ} {U : EuclideanSpace ℝ (Fin N) → ℝ}
    (hU : HarmonicOnNhd U (Metric.ball 0 1)) (hbound : ∀ x ∈ Metric.ball 0 1, |U x| ≤ 1) :
    ‖∇ U 0‖ ≤ harmonicSchwarzConst N := by
  simpa only [finrank_euclideanSpace_fin] using
    hU.norm_gradient_zero_le_harmonicSchwarzConst hbound

/-- **Harmonic Schwarz lemma on the unit ball (measure-ratio form)**: for $N = n + 1$,
if $U$ is real-valued and harmonic on the open unit ball of $\mathbb{R}^{n+1}$ with
$|U(x)| \le 1$ there, then
$\|\nabla U(0)\| \le 2\,m_n(\mathbb{B}^n) / m_{n+1}(\mathbb{B}^{n+1})$. -/
theorem schwarz_harmonic_ball_measure_ratio {n : ℕ} {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hU : HarmonicOnNhd U (Metric.ball 0 1)) (hbound : ∀ x ∈ Metric.ball 0 1, |U x| ≤ 1) :
    ‖∇ U 0‖ ≤
      2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) /
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  rw [← harmonicSchwarzConst_succ]
  exact schwarz_harmonic_ball hU hbound

/-- **Harmonic Schwarz lemma on the unit ball (normed-space-valued form)**: if $U$ takes values
in a real normed space $F$, is harmonic on the open unit ball of $\mathbb{R}^N$, and satisfies
$\|U(x)\| \le 1$ there, then $\|D U(0)\| \le K_N$. -/
theorem schwarz_harmonic_ball_fderiv {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : EuclideanSpace ℝ (Fin N) → F}
    (hU : HarmonicOnNhd U (Metric.ball 0 1)) (hbound : ∀ x ∈ Metric.ball 0 1, ‖U x‖ ≤ 1) :
    ‖fderiv ℝ U 0‖ ≤ harmonicSchwarzConst N := by
  simpa only [finrank_euclideanSpace_fin] using
    hU.norm_fderiv_zero_le_harmonicSchwarzConst hbound

end UnitBallSchwarz

/-! ### 2. Interior Derivative-to-Boundary-Distance Estimates -/

section DistanceBounds

/-- **Interior Fr\'echet-derivative-to-boundary-distance bound**: for any open set
$D \subseteq \mathbb{R}^N$ and any harmonic map $U : \mathbb{R}^N \to F$ satisfying $\|U(y)\| \le M$
on $D$, at every $x \in D$,
$$\|D U(x)\| \le \frac{K_N M}{\mathrm{dist}(x, \partial D)}.$$ -/
theorem harmonic_fderiv_distance_bound {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {D : Set (EuclideanSpace ℝ (Fin N))} (hD : IsOpen D)
    {U : EuclideanSpace ℝ (Fin N) → F} (hU : HarmonicOnNhd U D) {M : ℝ}
    (hbound : ∀ y ∈ D, ‖U y‖ ≤ M) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ D) :
    ‖fderiv ℝ U x‖ ≤ harmonicSchwarzConst N * M / Metric.infDist x (frontier D) := by
  by_cases hfront : (frontier D).Nonempty
  · simpa only [finrank_euclideanSpace_fin] using
      hU.norm_fderiv_le_mul_div_infDist_frontier hD hfront hbound hx
  · rw [Set.not_nonempty_iff_eq_empty] at hfront
    have hclosed : IsClosed D := by
      rw [← closure_subset_iff_isClosed]
      intro y hy
      by_contra hyD
      have hyf : y ∈ frontier D := ⟨hy, by rwa [hD.interior_eq]⟩
      rw [hfront] at hyf
      exact hyf
    have huniv : D = Set.univ := IsClopen.eq_univ ⟨hclosed, hD⟩ ⟨x, hx⟩
    have hU_univ : HarmonicOnNhd U Set.univ := huniv ▸ hU
    have hbound_univ : ∀ y, ‖U y‖ ≤ M := fun y ↦ hbound y (huniv ▸ Set.mem_univ y)
    have hf0 : fderiv ℝ U x = 0 := hU_univ.fderiv_eq_zero_of_univ_bdd hbound_univ x
    rw [hf0, norm_zero, hfront, Metric.infDist_empty, div_zero]

/-- **Interior gradient-to-boundary-distance bound ($M$-bounded form)**: for any open set
$D \subseteq \mathbb{R}^N$ and any real-valued harmonic function $U$ with $|U(y)| \le M$ on $D$,
$$\|\nabla U(x)\| \le \frac{K_N M}{\mathrm{dist}(x, \partial D)}, \qquad x \in D.$$ -/
theorem harmonic_gradient_distance_bound_of_le {N : ℕ} {D : Set (EuclideanSpace ℝ (Fin N))}
    (hD : IsOpen D) {U : EuclideanSpace ℝ (Fin N) → ℝ} (hU : HarmonicOnNhd U D) {M : ℝ}
    (hbound : ∀ y ∈ D, |U y| ≤ M) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ D) :
    ‖∇ U x‖ ≤ harmonicSchwarzConst N * M / Metric.infDist x (frontier D) := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  exact harmonic_fderiv_distance_bound hD hU
    (fun y hy ↦ by simpa only [Real.norm_eq_abs] using hbound y hy) hx

/-- **Interior gradient-to-boundary-distance bound (supremum form)**: for any open set
$D \subseteq \mathbb{R}^N$ and any real-valued harmonic function $U$ bounded on $D$,
$$\|\nabla U(x)\| \le \frac{K_N}{\mathrm{dist}(x, \partial D)} \sup_{y \in D} |U(y)|,
  \qquad x \in D.$$ -/
theorem harmonic_gradient_distance_bound {N : ℕ} {D : Set (EuclideanSpace ℝ (Fin N))}
    (hD : IsOpen D) {U : EuclideanSpace ℝ (Fin N) → ℝ} (hU : HarmonicOnNhd U D)
    (hbdd : BddAbove ((fun y ↦ |U y|) '' D)) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ D) :
    ‖∇ U x‖ ≤
      harmonicSchwarzConst N * sSup ((fun y ↦ |U y|) '' D) / Metric.infDist x (frontier D) :=
  harmonic_gradient_distance_bound_of_le hD hU (fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩) hx

/-- **Interior directional-derivative-to-boundary-distance bound (general direction, $M$-bounded
form)**: for any open set $D \subseteq \mathbb{R}^N$, real-valued harmonic $U$ with $|U(y)| \le M$
on $D$, $x \in D$, and $v \in \mathbb{R}^N$,
$$|D U(x)(v)| \le \frac{K_N M}{\mathrm{dist}(x, \partial D)} \|v\|.$$ -/
theorem harmonic_directional_deriv_distance_bound_of_le {N : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin N))} (hD : IsOpen D) {U : EuclideanSpace ℝ (Fin N) → ℝ}
    (hU : HarmonicOnNhd U D) {M : ℝ} (hbound : ∀ y ∈ D, |U y| ≤ M)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ D) (v : EuclideanSpace ℝ (Fin N)) :
    |fderiv ℝ U x v| ≤
      harmonicSchwarzConst N * M / Metric.infDist x (frontier D) * ‖v‖ := by
  have hnorm : ‖fderiv ℝ U x‖ ≤ harmonicSchwarzConst N * M / Metric.infDist x (frontier D) :=
    harmonic_fderiv_distance_bound hD hU
      (fun y hy ↦ by simpa only [Real.norm_eq_abs] using hbound y hy) hx
  calc
    |fderiv ℝ U x v| = ‖fderiv ℝ U x v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ U x‖ * ‖v‖ := (fderiv ℝ U x).le_opNorm v
    _ ≤ harmonicSchwarzConst N * M / Metric.infDist x (frontier D) * ‖v‖ :=
      mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)

/-- **Interior directional-derivative-to-boundary-distance bound (unit direction, $M$-bounded
form)**: for $\|\ell\| = 1$ and $|U(y)| \le M$ on $D$,
$$|D U(x)(\ell)| \le \frac{K_N M}{\mathrm{dist}(x, \partial D)}.$$ -/
theorem harmonic_directional_deriv_distance_bound_unit_of_le {N : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin N))} (hD : IsOpen D) {U : EuclideanSpace ℝ (Fin N) → ℝ}
    (hU : HarmonicOnNhd U D) {M : ℝ} (hbound : ∀ y ∈ D, |U y| ≤ M)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ D) {ℓ : EuclideanSpace ℝ (Fin N)}
    (hℓ : ‖ℓ‖ = 1) :
    |fderiv ℝ U x ℓ| ≤ harmonicSchwarzConst N * M / Metric.infDist x (frontier D) := by
  simpa only [hℓ, mul_one] using
    harmonic_directional_deriv_distance_bound_of_le hD hU hbound hx ℓ

/-- **Interior directional-derivative-to-boundary-distance bound (unit direction, supremum form)**:
for $\|\ell\| = 1$ and $U$ bounded and harmonic on open $D$,
$$|D U(x)(\ell)| \le \frac{K_N}{\mathrm{dist}(x, \partial D)} \sup_{y \in D} |U(y)|.$$ -/
theorem harmonic_directional_deriv_distance_bound {N : ℕ} {D : Set (EuclideanSpace ℝ (Fin N))}
    (hD : IsOpen D) {U : EuclideanSpace ℝ (Fin N) → ℝ} (hU : HarmonicOnNhd U D)
    (hbdd : BddAbove ((fun y ↦ |U y|) '' D)) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ D)
    {ℓ : EuclideanSpace ℝ (Fin N)} (hℓ : ‖ℓ‖ = 1) :
    |fderiv ℝ U x ℓ| ≤
      harmonicSchwarzConst N * sSup ((fun y ↦ |U y|) '' D) / Metric.infDist x (frontier D) :=
  harmonic_directional_deriv_distance_bound_unit_of_le hD hU
    (fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩) hx hℓ

private lemma deriv_comp_add_smul_zero_of_harmonicAt {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : E → F} {x : E} (hU : HarmonicAt U x) (v : E) :
    deriv (fun t : ℝ ↦ U (x + t • v)) 0 = fderiv ℝ U x v := by
  have hdiff : DifferentiableAt ℝ U x := hU.1.differentiableAt two_ne_zero
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ U (x + t • v)) (fderiv ℝ U x v) 0 := by
    have hUx : HasFDerivAt U (fderiv ℝ U x) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
    exact hUx.comp_hasDerivAt 0 hline
  exact hcomp.deriv

/-- **Interior line-derivative-to-boundary-distance bound ($M$-bounded form)**: for $\|\ell\| = 1$
and $|U(y)| \le M$ on open $D$,
$$\left|\left.\frac{d}{dt}\right|_{t=0} U(x + t\ell)\right| \le
  \frac{K_N M}{\mathrm{dist}(x, \partial D)}.$$ -/
theorem harmonic_lineDeriv_distance_bound_of_le {N : ℕ} {D : Set (EuclideanSpace ℝ (Fin N))}
    (hD : IsOpen D) {U : EuclideanSpace ℝ (Fin N) → ℝ} (hU : HarmonicOnNhd U D) {M : ℝ}
    (hbound : ∀ y ∈ D, |U y| ≤ M) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ D)
    {ℓ : EuclideanSpace ℝ (Fin N)} (hℓ : ‖ℓ‖ = 1) :
    |deriv (fun t : ℝ ↦ U (x + t • ℓ)) 0| ≤
      harmonicSchwarzConst N * M / Metric.infDist x (frontier D) := by
  rw [deriv_comp_add_smul_zero_of_harmonicAt (hU x hx) ℓ]
  exact harmonic_directional_deriv_distance_bound_unit_of_le hD hU hbound hx hℓ

/-- **Interior line-derivative-to-boundary-distance bound (supremum form)**: for $\|\ell\| = 1$
and $U$ bounded and harmonic on open $D$,
$$\left|\left.\frac{d}{dt}\right|_{t=0} U(x + t\ell)\right| \le
  \frac{K_N}{\mathrm{dist}(x, \partial D)} \sup_{y \in D} |U(y)|.$$ -/
theorem harmonic_lineDeriv_distance_bound {N : ℕ} {D : Set (EuclideanSpace ℝ (Fin N))}
    (hD : IsOpen D) {U : EuclideanSpace ℝ (Fin N) → ℝ} (hU : HarmonicOnNhd U D)
    (hbdd : BddAbove ((fun y ↦ |U y|) '' D)) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ D)
    {ℓ : EuclideanSpace ℝ (Fin N)} (hℓ : ‖ℓ‖ = 1) :
    |deriv (fun t : ℝ ↦ U (x + t • ℓ)) 0| ≤
      harmonicSchwarzConst N * sSup ((fun y ↦ |U y|) '' D) / Metric.infDist x (frontier D) :=
  harmonic_lineDeriv_distance_bound_of_le hD hU (fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩) hx hℓ

/-- **Interior partial-derivative-to-boundary-distance bound ($M$-bounded form)**: for any
coordinate index $i : \mathrm{Fin}\ N$ and $|U(y)| \le M$ on open $D$,
$$\left|\frac{\partial U}{\partial x_i}(x)\right| \le
  \frac{K_N M}{\mathrm{dist}(x, \partial D)}.$$ -/
theorem harmonic_partial_deriv_distance_bound_of_le {N : ℕ} {D : Set (EuclideanSpace ℝ (Fin N))}
    (hD : IsOpen D) {U : EuclideanSpace ℝ (Fin N) → ℝ} (hU : HarmonicOnNhd U D) {M : ℝ}
    (hbound : ∀ y ∈ D, |U y| ≤ M) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ D) (i : Fin N) :
    |fderiv ℝ U x (EuclideanSpace.single i 1)| ≤
      harmonicSchwarzConst N * M / Metric.infDist x (frontier D) :=
  harmonic_directional_deriv_distance_bound_unit_of_le hD hU hbound hx (by simp)

/-- **Interior partial-derivative-to-boundary-distance bound (supremum form)**: for any
coordinate index $i : \mathrm{Fin}\ N$ and $U$ bounded and harmonic on open $D$,
$$\left|\frac{\partial U}{\partial x_i}(x)\right| \le
  \frac{K_N}{\mathrm{dist}(x, \partial D)} \sup_{y \in D} |U(y)|.$$ -/
theorem harmonic_partial_deriv_distance_bound {N : ℕ} {D : Set (EuclideanSpace ℝ (Fin N))}
    (hD : IsOpen D) {U : EuclideanSpace ℝ (Fin N) → ℝ} (hU : HarmonicOnNhd U D)
    (hbdd : BddAbove ((fun y ↦ |U y|) '' D)) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ D)
    (i : Fin N) :
    |fderiv ℝ U x (EuclideanSpace.single i 1)| ≤
      harmonicSchwarzConst N * sSup ((fun y ↦ |U y|) '' D) / Metric.infDist x (frontier D) :=
  harmonic_partial_deriv_distance_bound_of_le hD hU (fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩) hx i

/-- **Asymptotic Fr\'echet-derivative decay as boundary distance tends to infinity**: for a
bounded harmonic map $U : \mathbb{R}^N \to F$ on an open set $D \subseteq \mathbb{R}^N$,
$\|D U(x)\| \to 0$ as $\mathrm{dist}(x, \partial D) \to \infty$ inside $D$. -/
theorem tendsto_norm_fderiv_infDist_frontier_of_isOpen {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set (EuclideanSpace ℝ (Fin N))}
    (hD : IsOpen D) {U : EuclideanSpace ℝ (Fin N) → F} (hU : HarmonicOnNhd U D) {M : ℝ}
    (hbound : ∀ y ∈ D, ‖U y‖ ≤ M) :
    Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖fderiv ℝ U x‖)
      (Filter.comap (fun x : EuclideanSpace ℝ (Fin N) ↦ Metric.infDist x (frontier D))
        Filter.atTop ⊓ Filter.principal D)
      (𝓝 0) :=
  hU.tendsto_norm_fderiv_infDist_frontier hD hbound

/-- **Asymptotic gradient decay as boundary distance tends to infinity ($M$-bounded form)**: for
a bounded real-valued harmonic function $U$ on an open set $D \subseteq \mathbb{R}^N$,
$\|\nabla U(x)\| \to 0$ as $\mathrm{dist}(x, \partial D) \to \infty$ inside $D$. -/
theorem tendsto_norm_gradient_infDist_frontier_of_isOpen {N : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin N))} (hD : IsOpen D) {U : EuclideanSpace ℝ (Fin N) → ℝ}
    (hU : HarmonicOnNhd U D) {M : ℝ} (hbound : ∀ y ∈ D, |U y| ≤ M) :
    Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖∇ U x‖)
      (Filter.comap (fun x : EuclideanSpace ℝ (Fin N) ↦ Metric.infDist x (frontier D))
        Filter.atTop ⊓ Filter.principal D)
      (𝓝 0) :=
  hU.tendsto_norm_gradient_infDist_frontier hD hbound

/-- **Asymptotic gradient decay as boundary distance tends to infinity (`BddAbove` form)**:
for a real-valued harmonic function $U$ bounded on an open set $D \subseteq \mathbb{R}^N$,
$\|\nabla U(x)\| \to 0$ as $\mathrm{dist}(x, \partial D) \to \infty$ inside $D$. -/
theorem tendsto_norm_gradient_infDist_frontier_of_isOpen_of_bddAbove {N : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin N))} (hD : IsOpen D) {U : EuclideanSpace ℝ (Fin N) → ℝ}
    (hU : HarmonicOnNhd U D) (hbdd : BddAbove ((fun y ↦ |U y|) '' D)) :
    Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖∇ U x‖)
      (Filter.comap (fun x : EuclideanSpace ℝ (Fin N) ↦ Metric.infDist x (frontier D))
        Filter.atTop ⊓ Filter.principal D)
      (𝓝 0) :=
  tendsto_norm_gradient_infDist_frontier_of_isOpen hD hU (fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩)

/-- **Asymptotic directional-derivative decay as boundary distance tends to infinity**: for a
bounded real-valued harmonic function $U$ on an open set $D \subseteq \mathbb{R}^N$ and any
direction $v \in \mathbb{R}^N$, $|D U(x)(v)| \to 0$ as $\mathrm{dist}(x, \partial D) \to \infty$
inside $D$. -/
theorem tendsto_abs_directional_deriv_infDist_frontier_of_isOpen {N : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin N))} (hD : IsOpen D) {U : EuclideanSpace ℝ (Fin N) → ℝ}
    (hU : HarmonicOnNhd U D) {M : ℝ} (hbound : ∀ y ∈ D, |U y| ≤ M)
    (v : EuclideanSpace ℝ (Fin N)) :
    Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ |fderiv ℝ U x v|)
      (Filter.comap (fun x : EuclideanSpace ℝ (Fin N) ↦ Metric.infDist x (frontier D))
        Filter.atTop ⊓ Filter.principal D)
      (𝓝 0) := by
  have hnorm :
      Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖fderiv ℝ U x‖ * ‖v‖)
        (Filter.comap (fun x : EuclideanSpace ℝ (Fin N) ↦ Metric.infDist x (frontier D))
          Filter.atTop ⊓ Filter.principal D)
        (𝓝 (0 * ‖v‖)) :=
    (tendsto_norm_fderiv_infDist_frontier_of_isOpen hD hU
      (fun y hy ↦ by simpa only [Real.norm_eq_abs] using hbound y hy)).mul_const ‖v‖
  rw [zero_mul] at hnorm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm
    (fun x ↦ abs_nonneg _) (fun x ↦ ?_)
  simpa only [Real.norm_eq_abs] using (fderiv ℝ U x).le_opNorm v

end DistanceBounds

/-! ### 3. Vertical Line Derivatives and Translation Invariance -/

section VerticalDerivatives

/-- `HasDerivAt` for $s \mapsto U(\mathrm{verticalShift}\ n\ x\ s)$ at $t$. -/
theorem hasDerivAt_comp_verticalShift {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : EuclideanSpace ℝ (Fin (n + 1)) → F}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {t : ℝ}
    (hU : DifferentiableAt ℝ U (verticalShift n x t)) :
    HasDerivAt (fun s : ℝ ↦ U (verticalShift n x s))
      (fderiv ℝ U (verticalShift n x t) (verticalUnitVec n)) t :=
  hU.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_verticalShift n x t)

/-- `deriv` of $s \mapsto U(\mathrm{verticalShift}\ n\ x\ s)$ at $t$. -/
theorem deriv_comp_verticalShift {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : EuclideanSpace ℝ (Fin (n + 1)) → F}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {t : ℝ}
    (hU : DifferentiableAt ℝ U (verticalShift n x t)) :
    deriv (fun s : ℝ ↦ U (verticalShift n x s)) t =
      fderiv ℝ U (verticalShift n x t) (verticalUnitVec n) :=
  (hasDerivAt_comp_verticalShift hU).deriv

/-- `HasDerivAt` for $s \mapsto U(\mathrm{epigraphPoint}\ n\ x'\ s)$ at $t$. -/
theorem hasDerivAt_comp_epigraphPoint {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : EuclideanSpace ℝ (Fin (n + 1)) → F}
    {x' : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hU : DifferentiableAt ℝ U (epigraphPoint n x' t)) :
    HasDerivAt (fun s : ℝ ↦ U (epigraphPoint n x' s))
      (fderiv ℝ U (epigraphPoint n x' t) (verticalUnitVec n)) t :=
  hU.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_epigraphPoint n x' t)

/-- `deriv` of $s \mapsto U(\mathrm{epigraphPoint}\ n\ x'\ s)$ at $t$. -/
theorem deriv_comp_epigraphPoint {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : EuclideanSpace ℝ (Fin (n + 1)) → F}
    {x' : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hU : DifferentiableAt ℝ U (epigraphPoint n x' t)) :
    deriv (fun s : ℝ ↦ U (epigraphPoint n x' s)) t =
      fderiv ℝ U (epigraphPoint n x' t) (verticalUnitVec n) :=
  (hasDerivAt_comp_epigraphPoint hU).deriv

private lemma epigraphPoint_eq_add_smul (n : ℕ) (x' : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    epigraphPoint n x' s = epigraphPoint n x' 0 + s • verticalUnitVec n := by
  rw [← verticalShift_def, verticalShift_epigraphPoint, zero_add]

/-- Second iterated derivative along the vertical line $s \mapsto
U(\mathrm{epigraphPoint}\ n\ x'\ s)$ when $U$ is harmonic at
$\mathrm{epigraphPoint}\ n\ x'\ t$. -/
theorem iteratedDeriv_two_comp_epigraphPoint {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : EuclideanSpace ℝ (Fin (n + 1)) → F}
    {x' : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hU : HarmonicAt U (epigraphPoint n x' t)) :
    iteratedDeriv 2 (fun s : ℝ ↦ U (epigraphPoint n x' s)) t =
      fderiv ℝ (fun y ↦ fderiv ℝ U y (verticalUnitVec n)) (epigraphPoint n x' t)
        (verticalUnitVec n) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun s ↦ epigraphPoint n x' s
  have hγ_eq : γ = fun s : ℝ ↦ epigraphPoint n x' 0 + s • verticalUnitVec n :=
    funext (epigraphPoint_eq_add_smul n x')
  have hγ_cd : ContDiffAt ℝ 2 γ t := by
    rw [hγ_eq]
    exact (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have h2 := TauCeti.iteratedDeriv_two_comp (f := U) (γ := γ) hU.1 hγ_cd
  have hγ_d1 : deriv γ t = verticalUnitVec n := deriv_epigraphPoint n x' t
  have hγ_d1_all : deriv γ = fun _ ↦ verticalUnitVec n := by
    funext s
    exact deriv_epigraphPoint n x' s
  have hγ_d2 : iteratedDeriv 2 γ t = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hγ_d1_all]
    simp
  rw [hγ_d1, hγ_d2, map_zero, add_zero] at h2
  have hfd :
      fderiv ℝ (fun y ↦ fderiv ℝ U y (verticalUnitVec n)) (epigraphPoint n x' t) =
        (fderiv ℝ (fderiv ℝ U) (epigraphPoint n x' t)).flip (verticalUnitVec n) :=
    (hU.1.hasFDerivAt_fderiv_apply le_rfl (verticalUnitVec n)).fderiv
  have hev :
      fderiv ℝ (fderiv ℝ U) (epigraphPoint n x' t) (verticalUnitVec n) (verticalUnitVec n) =
        fderiv ℝ (fun y ↦ fderiv ℝ U y (verticalUnitVec n)) (epigraphPoint n x' t)
          (verticalUnitVec n) := by
    simpa [ContinuousLinearMap.flip_apply] using
      (DFunLike.congr_fun hfd (verticalUnitVec n)).symm
  simpa [γ, Function.comp_def] using h2.trans hev

/-- A harmonic map restricted to a vertical line segment contained in its domain is $C^2$ on
that parameter set. -/
theorem contDiffOn_harmonic_comp_epigraphPoint {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {U : EuclideanSpace ℝ (Fin (n + 1)) → F} (hU : HarmonicOnNhd U D)
    {x' : EuclideanSpace ℝ (Fin n)} {sI : Set ℝ}
    (hsI : (fun s ↦ epigraphPoint n x' s) '' sI ⊆ D) :
    ContDiffOn ℝ 2 (fun s ↦ U (epigraphPoint n x' s)) sI := by
  have hγ : ContDiff ℝ 2 (fun s : ℝ ↦ epigraphPoint n x' s) := by
    have hγ_eq : (fun s : ℝ ↦ epigraphPoint n x' s) =
        fun s : ℝ ↦ epigraphPoint n x' 0 + s • verticalUnitVec n :=
      funext (epigraphPoint_eq_add_smul n x')
    rw [hγ_eq]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  intro s hs
  have hsD : epigraphPoint n x' s ∈ D := hsI ⟨s, hs, rfl⟩
  exact ((hU (epigraphPoint n x' s) hsD).1.comp s hγ.contDiffAt).contDiffWithinAt

/-- Mixed second directional derivatives of a harmonic map commute. -/
theorem fderiv_apply_comm_of_harmonicAt {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : EuclideanSpace ℝ (Fin N) → F} {x : EuclideanSpace ℝ (Fin N)}
    (hU : HarmonicAt U x) (v w : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fun y ↦ fderiv ℝ U y v) x w = fderiv ℝ (fun y ↦ fderiv ℝ U y w) x v :=
  TauCeti.fderiv_fderiv_apply_comm hU.1 (by simp) v w

/-- Harmonicity at a point is invariant under vertical translation `verticalShift`. -/
theorem harmonicAt_comp_verticalShift_iff {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : EuclideanSpace ℝ (Fin (n + 1)) → F}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {lam : ℝ} :
    HarmonicAt (fun y ↦ U (verticalShift n y lam)) x ↔
      HarmonicAt U (verticalShift n x lam) := by
  simpa only [verticalShift_def] using
    (TauCeti.harmonicAt_comp_add_right_iff (f := U) (x := x) (a := lam • verticalUnitVec n))

/-- Nonnegative vertical translation preserves harmonicity on `strictEpigraph Ψ`. -/
theorem harmonicOnNhd_verticalShift_of_mem_strictEpigraph {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : EuclideanSpace ℝ (Fin (n + 1)) → F} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    HarmonicOnNhd (fun x ↦ U (verticalShift n x lam)) (strictEpigraph Ψ) := by
  intro x hx
  exact harmonicAt_comp_verticalShift_iff.mpr (hU _ (verticalShift_mem_strictEpigraph hx hlam))

/-- Fr\'echet derivative of the vertical translation
$y \mapsto U(\mathrm{verticalShift}\ n\ y\ \lambda)$. -/
theorem fderiv_comp_verticalShift_fst {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (U : EuclideanSpace ℝ (Fin (n + 1)) → F)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (lam : ℝ) :
    fderiv ℝ (fun y ↦ U (verticalShift n y lam)) x = fderiv ℝ U (verticalShift n x lam) := by
  have heq : (fun y ↦ U (verticalShift n y lam)) =
      fun y ↦ U (y + lam • verticalUnitVec n) := by
    funext y
    rw [verticalShift_def]
  rw [heq, fderiv_comp_add_right (lam • verticalUnitVec n), verticalShift_def]

/-- `HasDerivAt` for the directional derivative along a vertical line $s \mapsto D U(x_s)(v)$
when $U$ is harmonic at $x_t$. -/
theorem hasDerivAt_fderiv_comp_verticalShift {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : EuclideanSpace ℝ (Fin (n + 1)) → F}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {t : ℝ}
    (hU : HarmonicAt U (verticalShift n x t)) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ U (verticalShift n x s) v)
      (fderiv ℝ (fun y ↦ fderiv ℝ U y v) (verticalShift n x t) (verticalUnitVec n)) t := by
  have h1 := hU.1.hasFDerivAt_fderiv_apply le_rfl v
  have hcomp := h1.comp_hasDerivAt t (hasDerivAt_verticalShift n x t)
  have hfd :
      fderiv ℝ (fun y ↦ fderiv ℝ U y v) (verticalShift n x t) =
        (fderiv ℝ (fderiv ℝ U) (verticalShift n x t)).flip v :=
    h1.fderiv
  rw [← DFunLike.congr_fun hfd (verticalUnitVec n)] at hcomp
  exact hcomp

end VerticalDerivatives

/-! ### 4. Exact Part I Quadratic Root and Constant Bounds -/

section PartOneGamma

/-- The unique solution $\gamma \in (0, 1)$ of $2 \gamma K_{n+1} / (1 - \gamma)^2 = 1/2$,
namely $\gamma = 1 + 2 K_{n+1} - 2\sqrt{K_{n+1}(K_{n+1} + 1)}$. -/
noncomputable def partOneGamma (n : ℕ) : ℝ :=
  1 + 2 * harmonicSchwarzConst (n + 1) -
    2 * √(harmonicSchwarzConst (n + 1) * (harmonicSchwarzConst (n + 1) + 1))

/-- Explicit defining formula for `partOneGamma`. -/
theorem partOneGamma_def (n : ℕ) :
    partOneGamma n =
      1 + 2 * harmonicSchwarzConst (n + 1) -
        2 * √(harmonicSchwarzConst (n + 1) * (harmonicSchwarzConst (n + 1) + 1)) := by
  rw [partOneGamma]

private lemma partOneGamma_conjugate_mul (n : ℕ) :
    partOneGamma n *
      (1 + 2 * harmonicSchwarzConst (n + 1) +
        2 * √(harmonicSchwarzConst (n + 1) * (harmonicSchwarzConst (n + 1) + 1))) = 1 := by
  let K : ℝ := harmonicSchwarzConst (n + 1)
  have hK0 : 0 ≤ K := harmonicSchwarzConst_nonneg (n + 1)
  have hrad : 0 ≤ K * (K + 1) := mul_nonneg hK0 (by linarith)
  have hsq : (√(K * (K + 1))) ^ 2 = K * (K + 1) := Real.sq_sqrt hrad
  rw [partOneGamma_def]
  change (1 + 2 * K - 2 * √(K * (K + 1))) * (1 + 2 * K + 2 * √(K * (K + 1))) = 1
  calc
    (1 + 2 * K - 2 * √(K * (K + 1))) * (1 + 2 * K + 2 * √(K * (K + 1)))
        = (1 + 2 * K) ^ 2 - 4 * (√(K * (K + 1))) ^ 2 := by ring
    _ = (1 + 2 * K) ^ 2 - 4 * (K * (K + 1)) := by rw [hsq]
    _ = 1 := by ring

private lemma partOneGamma_eq_inv (n : ℕ) :
    partOneGamma n =
      (1 + 2 * harmonicSchwarzConst (n + 1) +
        2 * √(harmonicSchwarzConst (n + 1) * (harmonicSchwarzConst (n + 1) + 1)))⁻¹ := by
  have hK : 1 ≤ harmonicSchwarzConst (n + 1) := one_le_harmonicSchwarzConst (Nat.succ_pos n)
  have hsqrt : 0 ≤ √(harmonicSchwarzConst (n + 1) * (harmonicSchwarzConst (n + 1) + 1)) :=
    Real.sqrt_nonneg _
  have hden_pos :
      0 < 1 + 2 * harmonicSchwarzConst (n + 1) +
        2 * √(harmonicSchwarzConst (n + 1) * (harmonicSchwarzConst (n + 1) + 1)) := by
    linarith
  exact eq_inv_of_mul_eq_one_left (partOneGamma_conjugate_mul n)

/-- Positivity of `partOneGamma n`. -/
theorem partOneGamma_pos (n : ℕ) : 0 < partOneGamma n := by
  rw [partOneGamma_eq_inv]
  have hK : 1 ≤ harmonicSchwarzConst (n + 1) := one_le_harmonicSchwarzConst (Nat.succ_pos n)
  have hsqrt : 0 ≤ √(harmonicSchwarzConst (n + 1) * (harmonicSchwarzConst (n + 1) + 1)) :=
    Real.sqrt_nonneg _
  positivity

/-- Upper bound `partOneGamma n < 1`. -/
theorem partOneGamma_lt_one (n : ℕ) : partOneGamma n < 1 := by
  rw [partOneGamma_eq_inv]
  have hK : 1 ≤ harmonicSchwarzConst (n + 1) := one_le_harmonicSchwarzConst (Nat.succ_pos n)
  have hsqrt : 0 ≤ √(harmonicSchwarzConst (n + 1) * (harmonicSchwarzConst (n + 1) + 1)) :=
    Real.sqrt_nonneg _
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- `partOneGamma n` lies in the open unit interval `(0, 1)`. -/
theorem partOneGamma_mem_Ioo (n : ℕ) : partOneGamma n ∈ Set.Ioo 0 1 :=
  ⟨partOneGamma_pos n, partOneGamma_lt_one n⟩

/-- `partOneGamma n` satisfies the Part I quadratic equation
`2 * γ * K_{n+1} / (1 - γ) ^ 2 = 1 / 2`. -/
theorem partOneGamma_eq (n : ℕ) :
    2 * partOneGamma n * harmonicSchwarzConst (n + 1) / (1 - partOneGamma n) ^ 2 = 1 / 2 := by
  let K : ℝ := harmonicSchwarzConst (n + 1)
  let s : ℝ := √(K * (K + 1))
  have hK0 : 0 ≤ K := harmonicSchwarzConst_nonneg (n + 1)
  have hsq : s ^ 2 = K * (K + 1) := Real.sq_sqrt (mul_nonneg hK0 (by linarith))
  have hne : 1 - partOneGamma n ≠ 0 := sub_ne_zero.mpr (partOneGamma_lt_one n).ne'
  have hquad : 4 * partOneGamma n * K = (1 - partOneGamma n) ^ 2 := by
    have hdiff : 4 * partOneGamma n * K - (1 - partOneGamma n) ^ 2 = 0 := by
      rw [partOneGamma_def]
      change 4 * (1 + 2 * K - 2 * s) * K - (1 - (1 + 2 * K - 2 * s)) ^ 2 = 0
      calc
        4 * (1 + 2 * K - 2 * s) * K - (1 - (1 + 2 * K - 2 * s)) ^ 2
            = 4 * K * (K + 1) - 4 * s ^ 2 := by ring
        _ = 4 * K * (K + 1) - 4 * (K * (K + 1)) := by rw [hsq]
        _ = 0 := by ring
    linarith
  rw [div_eq_div_iff (pow_ne_zero 2 hne) (by norm_num)]
  linarith

/-- `partOneGamma n` is the unique solution in `(0, 1)` to
`2 * γ * K_{n+1} / (1 - γ) ^ 2 = 1 / 2`. -/
theorem partOneGamma_unique {n : ℕ} {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (heq : 2 * γ * harmonicSchwarzConst (n + 1) / (1 - γ) ^ 2 = 1 / 2) :
    γ = partOneGamma n := by
  let K : ℝ := harmonicSchwarzConst (n + 1)
  let s : ℝ := √(K * (K + 1))
  let γ₁ : ℝ := 1 + 2 * K + 2 * s
  have hK1 : 1 ≤ K := one_le_harmonicSchwarzConst (Nat.succ_pos n)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hγ₁ : 1 < γ₁ := by dsimp [γ₁]; linarith
  have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.2.ne'
  have hquad : 4 * γ * K = (1 - γ) ^ 2 := by
    rw [div_eq_div_iff (pow_ne_zero 2 hne) (by norm_num)] at heq
    linarith
  have hmul : partOneGamma n * γ₁ = 1 := partOneGamma_conjugate_mul n
  have hsum : partOneGamma n + γ₁ = 2 * (1 + 2 * K) := by
    rw [partOneGamma_def]
    change (1 + 2 * K - 2 * s) + (1 + 2 * K + 2 * s) = 2 * (1 + 2 * K)
    ring
  have hfac : (γ - partOneGamma n) * (γ - γ₁) = 0 := by
    calc
      (γ - partOneGamma n) * (γ - γ₁)
          = γ ^ 2 - (partOneGamma n + γ₁) * γ + partOneGamma n * γ₁ := by ring
      _ = γ ^ 2 - 2 * (1 + 2 * K) * γ + 1 := by rw [hsum, hmul]
      _ = (1 - γ) ^ 2 - 4 * γ * K := by ring
      _ = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact sub_eq_zero.mp h0
  · exfalso
    linarith [hγ.2]

/-- Closed-form expression for `2 / partOneGamma n`. -/
theorem two_div_partOneGamma_eq (n : ℕ) :
    2 / partOneGamma n =
      2 + 4 * harmonicSchwarzConst (n + 1) +
        4 * √(harmonicSchwarzConst (n + 1) * (harmonicSchwarzConst (n + 1) + 1)) := by
  rw [div_eq_mul_inv, partOneGamma_eq_inv, inv_inv]
  ring

/-- Sharp strict upper bound `2 / partOneGamma n < 8 * K_{n+1} + 4`. -/
theorem two_div_partOneGamma_lt_add (n : ℕ) :
    2 / partOneGamma n < 8 * harmonicSchwarzConst (n + 1) + 4 := by
  let K : ℝ := harmonicSchwarzConst (n + 1)
  have hK1 : 1 ≤ K := one_le_harmonicSchwarzConst (Nat.succ_pos n)
  have hsqrt_lt : √(K * (K + 1)) < K + 1 / 2 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  rw [two_div_partOneGamma_eq]
  change 2 + 4 * K + 4 * √(K * (K + 1)) < 8 * K + 4
  linarith

/-- Non-strict upper bound `2 / partOneGamma n ≤ 8 * K_{n+1} + 4`. -/
theorem two_div_partOneGamma_le_add (n : ℕ) :
    2 / partOneGamma n ≤ 8 * harmonicSchwarzConst (n + 1) + 4 :=
  (two_div_partOneGamma_lt_add n).le

/-- Linear upper bound `2 / partOneGamma n ≤ 12 * K_{n+1}` for all `n : ℕ`. -/
theorem two_div_partOneGamma_le (n : ℕ) :
    2 / partOneGamma n ≤ 12 * harmonicSchwarzConst (n + 1) := by
  have hK1 : 1 ≤ harmonicSchwarzConst (n + 1) := one_le_harmonicSchwarzConst (Nat.succ_pos n)
  have hlt := two_div_partOneGamma_lt_add n
  linarith

/-- Refutation of $2 / \gamma \le 7 K_N$ for all $N = n + 1 \ge 1$: the exact Part I root
$\gamma = \mathrm{partOneGamma}\ n$ always satisfies $7 K_{n+1} < 2 / \gamma$. -/
theorem partOne_two_div_gamma_gt_seven_mul (n : ℕ) :
    7 * harmonicSchwarzConst (n + 1) < 2 / partOneGamma n := by
  let K : ℝ := harmonicSchwarzConst (n + 1)
  have hK1 : 1 ≤ K := one_le_harmonicSchwarzConst (Nat.succ_pos n)
  have hK_lt : K < √(K * (K + 1)) := by
    rw [Real.lt_sqrt (by linarith)]
    nlinarith
  rw [two_div_partOneGamma_eq]
  change 7 * K < 2 + 4 * K + 4 * √(K * (K + 1))
  linarith

/-- Any root $\gamma \in (0, 1)$ of $2 \gamma K_{n+1} / (1 - \gamma)^2 = 1/2$ satisfies
$7 K_{n+1} < 2 / \gamma$. -/
theorem partOne_two_div_gamma_gt_seven_mul_of_eq {n : ℕ} {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (heq : 2 * γ * harmonicSchwarzConst (n + 1) / (1 - γ) ^ 2 = 1 / 2) :
    7 * harmonicSchwarzConst (n + 1) < 2 / γ := by
  rw [partOneGamma_unique hγ heq]
  exact partOne_two_div_gamma_gt_seven_mul n

/-- Concrete $1$-dimensional counterexample ($N = 1$, $K_1 = 1$, $\gamma = 3 - 2\sqrt{2}$) showing
that the unique root $\gamma \in (0, 1)$ of $2 \gamma K_1 / (1 - \gamma)^2 = 1/2$ satisfies
$7 K_1 < 2 / \gamma$. -/
theorem exists_partOne_gamma_one_dim_counterexample :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      2 * γ * harmonicSchwarzConst 1 / (1 - γ) ^ 2 = 1 / 2 ∧
      7 * harmonicSchwarzConst 1 < 2 / γ :=
  ⟨partOneGamma 0, partOneGamma_mem_Ioo 0, partOneGamma_eq 0,
    partOne_two_div_gamma_gt_seven_mul 0⟩

/-- In dimension $N = 1$, every $\gamma \in (0, 1)$ solving
$2 \gamma K_1 / (1 - \gamma)^2 = 1/2$ satisfies $7 K_1 < 2 / \gamma$. -/
theorem forall_partOne_gamma_one_dim_gt_seven_mul {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (heq : 2 * γ * harmonicSchwarzConst 1 / (1 - γ) ^ 2 = 1 / 2) :
    7 * harmonicSchwarzConst 1 < 2 / γ :=
  partOne_two_div_gamma_gt_seven_mul_of_eq hγ heq

end PartOneGamma

/-! ### 5. Planar Isometry Between `ℂ` and `EuclideanSpace ℝ (Fin 2)` -/

section PlanarIsometry

/-- Linear isometric equivalence identifying `ℂ` with `EuclideanSpace ℝ (Fin 2)` via
$z \mapsto (\mathrm{Re}\, z, \mathrm{Im}\, z)$ and $(x_0, x_1) \mapsto x_0 + i x_1$. -/
noncomputable def complexEquivEuclideanTwo : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := !₂[z.re, z.im]
  invFun x := ⟨x 0, x 1⟩
  left_inv z := by
    apply Complex.ext <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> rfl
  map_add' z w := by
    ext i
    fin_cases i <;> simp
  map_smul' c z := by
    ext i
    fin_cases i <;> simp
  norm_map' z := by
    change ‖(!₂[z.re, z.im] : EuclideanSpace ℝ (Fin 2))‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg z), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]

/-- Defining formula for `complexEquivEuclideanTwo`. -/
theorem complexEquivEuclideanTwo_def (z : ℂ) :
    complexEquivEuclideanTwo z = !₂[z.re, z.im] := by
  rw [complexEquivEuclideanTwo]
  rfl

/-- Inverse evaluation formula for `complexEquivEuclideanTwo`. -/
theorem complexEquivEuclideanTwo_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    complexEquivEuclideanTwo.symm x = ⟨x 0, x 1⟩ := by
  rw [complexEquivEuclideanTwo]
  rfl

/-- First coordinate evaluation of `complexEquivEuclideanTwo`. -/
@[simp, grind =]
theorem complexEquivEuclideanTwo_apply_zero (z : ℂ) :
    complexEquivEuclideanTwo z 0 = z.re := by
  rw [complexEquivEuclideanTwo_def]
  rfl

/-- Second coordinate evaluation of `complexEquivEuclideanTwo`. -/
@[simp, grind =]
theorem complexEquivEuclideanTwo_apply_one (z : ℂ) :
    complexEquivEuclideanTwo z 1 = z.im := by
  rw [complexEquivEuclideanTwo_def]
  rfl

/-- Real part of `complexEquivEuclideanTwo.symm x`. -/
@[simp, grind =]
theorem complexEquivEuclideanTwo_symm_re (x : EuclideanSpace ℝ (Fin 2)) :
    (complexEquivEuclideanTwo.symm x).re = x 0 := by
  rw [complexEquivEuclideanTwo_symm_apply]

/-- Imaginary part of `complexEquivEuclideanTwo.symm x`. -/
@[simp, grind =]
theorem complexEquivEuclideanTwo_symm_im (x : EuclideanSpace ℝ (Fin 2)) :
    (complexEquivEuclideanTwo.symm x).im = x 1 := by
  rw [complexEquivEuclideanTwo_symm_apply]

/-- Horizontal projection of `complexEquivEuclideanTwo z` in `EuclideanSpace ℝ (Fin 1)`. -/
@[simp, grind =]
theorem complexEquivEuclideanTwo_epigraphProj (z : ℂ) :
    epigraphProj 1 (complexEquivEuclideanTwo z) = !₂[z.re] := by
  ext i
  fin_cases i
  simp

/-- Vertical coordinate of `complexEquivEuclideanTwo z`. -/
@[simp, grind =]
theorem complexEquivEuclideanTwo_epigraphLast (z : ℂ) :
    epigraphLast 1 (complexEquivEuclideanTwo z) = z.im := by
  rw [epigraphLast_apply]
  simp

/-- Representation of `complexEquivEuclideanTwo z` as an assembled epigraph point. -/
theorem complexEquivEuclideanTwo_apply_eq_epigraphPoint (z : ℂ) :
    complexEquivEuclideanTwo z = epigraphPoint 1 (!₂[z.re]) z.im := by
  apply epigraph_ext <;> simp

/-- Characterization of the upper half-plane `{z : ℂ | 0 < z.im}` as the preimage of
`strictEpigraph (fun _ : EuclideanSpace ℝ (Fin 1) ↦ 0)` under `complexEquivEuclideanTwo`. -/
theorem mem_strictEpigraph_zero_iff_im_pos (z : ℂ) :
    complexEquivEuclideanTwo z ∈ strictEpigraph (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) ↔
      0 < z.im := by
  simp

end PlanarIsometry

end Papers.arxiv_2507_14511

end
