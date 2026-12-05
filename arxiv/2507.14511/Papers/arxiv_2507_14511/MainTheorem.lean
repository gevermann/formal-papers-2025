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

public import Papers.arxiv_2507_14511.DerivativeBounds
public import Papers.arxiv_2507_14511.ExtensionDomain

/-!
# Global Hölder Continuity, Continuous Extension, and Equivalence for Bounded Harmonic Functions

This module establishes the scalar part of Marijan Markovi\'c's main theorem
(`arXiv:2507.14511v1`) on bounded harmonic functions on strict epigraphs
$E_\Psi = \{x = (x', x_N) \in \mathbb{R}^{n+1} : x_N > \Psi(x')\}$ of $L$-Lipschitz functions
$\Psi : \mathbb{R}^n \to \mathbb{R}$ ($N = n + 1 \ge 1$): Part III (global $\alpha$-H\"older
continuity from the Part II gradient bound and vertical $\alpha$-H\"older hypothesis), continuous
and $\alpha$-H\"older extension to the closed epigraph $\overline{E_\Psi}$, the full statement of
Theorem 1.1 (including the alternative derivation via $\mathrm{Lip}_\alpha$-extension domains in
Remark 2.4), and the abstract `(a) ↔ (b)` characterization with linear constant dependence.
(The vector-valued, complex-analytic, and witness modules appear in
`Papers.arxiv_2507_14511.VectorAndAnalytic`.)

## Main declarations

* `Papers.arxiv_2507_14511.partThreeConst`,
  `Papers.arxiv_2507_14511.partThreeConst_def`,
  `Papers.arxiv_2507_14511.partThreeConst_pos`,
  `Papers.arxiv_2507_14511.partThreeConst_nonneg`: the repaired Part III proportionality
  constant $(4L + 3) + \mathrm{partTwoConst}\ n\ L\ \alpha$.
* `Papers.arxiv_2507_14511.partThree_global_holder_of_gradient_bound`,
  `Papers.arxiv_2507_14511.partThree_global_holder`,
  `Papers.arxiv_2507_14511.partThree_global_holder_of_bddAbove`: Part III global
  $\alpha$-H\"older continuity and `Metric.holderSeminormOn` bounds from the gradient-distance and
  vertical H\"older estimates ($M$-bounded and `BddAbove` forms).
* `Papers.arxiv_2507_14511.continuousOn_extendFrom_closedEpigraph_of_holder`,
  `Papers.arxiv_2507_14511.epigraph_continuous_extension_of_holder`: canonical `extendFrom`
  continuous and global $\alpha$-H\"older extension from `strictEpigraph Ψ` to
  `closedEpigraph Ψ` for complete real normed targets and $\mathbb{R}$.
* `Papers.arxiv_2507_14511.main_theorem_of_le`,
  `Papers.arxiv_2507_14511.main_theorem_explicit`,
  `Papers.arxiv_2507_14511.main_theorem`: the full main theorem (vertical derivative bound,
  gradient bound, global $\alpha$-H\"older bound, continuous extension, and universal linear
  constants $A_1, A_2, A_3 \ge 0$ independent of $\Psi$, $U$, its uniform bound, and $C$).
* `Papers.arxiv_2507_14511.partThreeExtensionConst`,
  `Papers.arxiv_2507_14511.partThreeExtensionConst_def`,
  `Papers.arxiv_2507_14511.partThreeExtensionConst_pos`,
  `Papers.arxiv_2507_14511.partThreeExtensionConst_nonneg`,
  `Papers.arxiv_2507_14511.main_theorem_via_extensionDomain`: Remark 2.4 alternative derivation
  via `Metric.IsLipAlphaExtensionDomain` and `strictEpigraph_gradient_bound_to_global_holder`.
* `Papers.arxiv_2507_14511.vertical_holder_of_global_holder_normed`,
  `Papers.arxiv_2507_14511.harmonic_holder_iff_vertical_holder`,
  `Papers.arxiv_2507_14511.harmonic_holder_iff_vertical_holder_linear`: the abstract
  equivalence between uniform vertical $\alpha$-H\"older continuity and global $\alpha$-H\"older
  continuity on $E_\Psi$, with explicit linear dependence on $C$.

## Source correspondence

Corresponds to `Harmonic_on_Epigraph.tex` (`arXiv:2507.14511v1`):

* Abstract `(a) ↔ (b)` equivalence (lines 43--52):
  `Papers.arxiv_2507_14511.harmonic_holder_iff_vertical_holder` and
  `Papers.arxiv_2507_14511.harmonic_holder_iff_vertical_holder_linear`.
* Section 1, Theorem 1.1 (`\label{TH.MAIN}`, lines 103--127):
  `Papers.arxiv_2507_14511.main_theorem`,
  `Papers.arxiv_2507_14511.main_theorem_explicit`,
  `Papers.arxiv_2507_14511.main_theorem_of_le`, and
  `Papers.arxiv_2507_14511.epigraph_continuous_extension_of_holder`.
* Section 2, Proof of Theorem 1.1, Part III (lines 462--497):
  `Papers.arxiv_2507_14511.partThreeConst`,
  `Papers.arxiv_2507_14511.partThree_global_holder_of_gradient_bound`,
  `Papers.arxiv_2507_14511.partThree_global_holder`, and
  `Papers.arxiv_2507_14511.partThree_global_holder_of_bddAbove`.
* Section 2, Remark 2.4 alternative derivation (lines 512--555):
  `Papers.arxiv_2507_14511.partThreeExtensionConst` and
  `Papers.arxiv_2507_14511.main_theorem_via_extensionDomain`.

## Formalization Notes

In `Harmonic_on_Epigraph.tex` (`arXiv:2507.14511v1`), two quantitative constants in the proof of
Theorem 1.1 require repaired upper bounds, as established in the upstream modules:

1. **Part I constant (lines 374--381)**: for the unique root $\gamma \in (0, 1)$ of
   $2\gamma K_{n+1}/(1 - \gamma)^2 = 1/2$, we always have $7 K_{n+1} < 2/\gamma$ (proved in
   `Papers.arxiv_2507_14511.SchwarzEstimates`). Here `partOneConst n := 2 / partOneGamma n`
   provides the valid constant, satisfying `partOneConst n ≤ 8 * K_{n+1} + 4 ≤ 12 * K_{n+1}`.
2. **Part III segment offset (lines 466--496)**: the shift $\min\{\lambda, \lambda'\} =
   (1 + L)\|x - y\|$ does not guarantee $d(z, \partial E_\Psi) \ge \|x - y\|$ along
   $[x_\lambda, y_{\lambda'}]$ when $N \ge 3$ and $L$ is large (witnessed in
   `Papers.arxiv_2507_14511.EpigraphDistance`). Strengthening the offset threshold to
   $(1 + 2L)\|x - y\| \le \min\{\lambda, \lambda'\}$ restores
   $\|x - y\| \le \mathrm{dist}(z, \partial E_\Psi)$ along $[x_\lambda, y_{\lambda'}]$ and
   replaces $(2L + 3)C + C_2$ by $(4L + 3)C + C_2$, defining
   `partThreeConst n L α := (4 * (L : ℝ) + 3) + partTwoConst n L α`.
-/

public section

namespace Papers.arxiv_2507_14511

open Filter MeasureTheory Metric PaperLib Real Set InnerProductSpace
open scoped Gradient NNReal Topology

/-! ### 1. Part III Proportionality Constant and Segment Estimate -/

section PartThree

/-- The repaired Part III proportionality constant $(4L + 3) + \mathrm{partTwoConst}\ n\ L\ \alpha$,
where the strengthened shift threshold $(1 + 2L)\|x - y\|$ contributes $4L + 3$ and Part II
contributes `partTwoConst n L α`. -/
noncomputable def partThreeConst (n : ℕ) (L : ℝ≥0) (α : ℝ) : ℝ :=
  (4 * (L : ℝ) + 3) + partTwoConst n L α

/-- Defining formula for `partThreeConst`. -/
theorem partThreeConst_def (n : ℕ) (L : ℝ≥0) (α : ℝ) :
    partThreeConst n L α = (4 * (L : ℝ) + 3) + partTwoConst n L α := by
  rw [partThreeConst]

/-- Positivity of `partThreeConst n L α` for `α < 1`. -/
theorem partThreeConst_pos {n : ℕ} {L : ℝ≥0} {α : ℝ} (hα₁ : α < 1) :
    0 < partThreeConst n L α := by
  rw [partThreeConst_def]
  have h2 : 0 < partTwoConst n L α := partTwoConst_pos hα₁
  linarith [L.coe_nonneg]

/-- Nonnegativity of `partThreeConst n L α` for `α < 1`. -/
theorem partThreeConst_nonneg {n : ℕ} {L : ℝ≥0} {α : ℝ} (hα₁ : α < 1) :
    0 ≤ partThreeConst n L α :=
  (partThreeConst_pos hα₁).le

private lemma nonneg_of_vertical_holder_normed {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : EuclideanSpace ℝ (Fin (n + 1)) → F} {C α : ℝ}
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        ‖U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)‖ ≤ C * |xN - yN| ^ α) :
    0 ≤ C := by
  have h0 := hvert 0 (Ψ 0 + 1) (Ψ 0 + 2) (by linarith) (by linarith)
  have hdiff : |(Ψ 0 + 1) - (Ψ 0 + 2)| = 1 := by norm_num
  rw [hdiff, Real.one_rpow, mul_one] at h0
  exact (norm_nonneg _).trans h0

private lemma nonneg_of_gradient_bound {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : Continuous Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {C₂ α : ℝ}
    (hgrad : ∀ z ∈ strictEpigraph Ψ,
      ‖∇ U z‖ ≤ C₂ * Metric.infDist z (frontier (strictEpigraph Ψ)) ^ (α - 1)) :
    0 ≤ C₂ := by
  obtain ⟨x₀, hx₀⟩ := strictEpigraph_nonempty Ψ
  have hd_pos : 0 < Metric.infDist x₀ (frontier (strictEpigraph Ψ)) :=
    infDist_frontier_strictEpigraph_pos hΨ hx₀
  have hrpow : 0 < Metric.infDist x₀ (frontier (strictEpigraph Ψ)) ^ (α - 1) :=
    Real.rpow_pos_of_pos hd_pos (α - 1)
  have hle : 0 ≤ C₂ * Metric.infDist x₀ (frontier (strictEpigraph Ψ)) ^ (α - 1) :=
    (norm_nonneg (∇ U x₀)).trans (hgrad x₀ hx₀)
  exact nonneg_of_mul_nonneg_left hle hrpow

/-- **Part III global $\alpha$-H\"older estimate from a boundary-distance gradient bound**: for an
$L$-Lipschitz function $\Psi : \mathbb{R}^n \to \mathbb{R}$ and $\alpha \in (0, 1)$, any function
$U$ differentiable on $E_\Psi$ satisfying both the gradient estimate
$\|\nabla U(z)\| \le C_2\,\mathrm{dist}(z, \partial E_\Psi)^{\alpha - 1}$ and the vertical
$\alpha$-H\"older bound with constant $C$ satisfies `Metric.IsGlobalHolderOn α U (strictEpigraph Ψ)`
and
$$|U(x) - U(y)| \le \bigl((4L + 3) C + C_2\bigr)\|x - y\|^\alpha, \qquad x, y \in E_\Psi.$$ -/
theorem partThree_global_holder_of_gradient_bound {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hU : DifferentiableOn ℝ U (strictEpigraph Ψ))
    {C C₂ α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hgrad : ∀ z ∈ strictEpigraph Ψ,
      ‖∇ U z‖ ≤ C₂ * Metric.infDist z (frontier (strictEpigraph Ψ)) ^ (α - 1))
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α) :
    Metric.IsGlobalHolderOn α U (strictEpigraph Ψ) ∧
      ∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
        |U x - U y| ≤ ((4 * (L : ℝ) + 3) * C + C₂) * ‖x - y‖ ^ α := by
  have hC : 0 ≤ C := nonneg_of_vertical_holder_normed (F := ℝ)
    (fun x' xN yN hxN hyN ↦ (Real.norm_eq_abs _).trans_le (hvert x' xN yN hxN hyN))
  have hC₂ : 0 ≤ C₂ := nonneg_of_gradient_bound hΨ.continuous hgrad
  have hL : 0 ≤ (4 * (L : ℝ) + 3) * C + C₂ := by
    have h4L : 0 ≤ 4 * (L : ℝ) + 3 := by linarith [L.coe_nonneg]
    positivity
  have hpt : ∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
      |U x - U y| ≤ ((4 * (L : ℝ) + 3) * C + C₂) * ‖x - y‖ ^ α := by
    intro x hx y hy
    rcases eq_or_ne x y with rfl | hxy
    · rw [sub_self, abs_zero, sub_self, norm_zero, Real.zero_rpow hα₀.ne', mul_zero]
    · have hnorm_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
      obtain ⟨lam, lam', hlam, hlam', heq, hmin, _, hrpow⟩ :=
        exists_verticalShift_pair_for_segment hxy (c := 1 + 2 * (L : ℝ))
          (by linarith [L.coe_nonneg])
      let xlam : EuclideanSpace ℝ (Fin (n + 1)) := verticalShift n x lam
      let ylam : EuclideanSpace ℝ (Fin (n + 1)) := verticalShift n y lam'
      have hx_vert : |U x - U xlam| ≤ C * lam ^ α := by
        have hx' : Ψ (epigraphProj n x) < epigraphLast n x := (mem_strictEpigraph_iff Ψ x).mp hx
        have hxl' : Ψ (epigraphProj n x) < epigraphLast n x + lam := by linarith
        have hv := hvert (epigraphProj n x) (epigraphLast n x) (epigraphLast n x + lam) hx' hxl'
        have hx_eq : epigraphPoint n (epigraphProj n x) (epigraphLast n x) = x :=
          epigraphPoint_epigraphProj_epigraphLast n x
        have hxl_eq : epigraphPoint n (epigraphProj n x) (epigraphLast n x + lam) = xlam := by
          dsimp only [xlam]
          rw [← verticalShift_epigraphPoint, hx_eq]
        have hsub_eq : |epigraphLast n x - (epigraphLast n x + lam)| = lam := by
          rw [sub_add_cancel_left, abs_neg, abs_of_pos hlam]
        rwa [hx_eq, hxl_eq, hsub_eq] at hv
      have hy_vert : |U ylam - U y| ≤ C * lam' ^ α := by
        have hy' : Ψ (epigraphProj n y) < epigraphLast n y := (mem_strictEpigraph_iff Ψ y).mp hy
        have hyl' : Ψ (epigraphProj n y) < epigraphLast n y + lam' := by linarith
        have hv := hvert (epigraphProj n y) (epigraphLast n y + lam') (epigraphLast n y) hyl' hy'
        have hy_eq : epigraphPoint n (epigraphProj n y) (epigraphLast n y) = y :=
          epigraphPoint_epigraphProj_epigraphLast n y
        have hyl_eq : epigraphPoint n (epigraphProj n y) (epigraphLast n y + lam') = ylam := by
          dsimp only [ylam]
          rw [← verticalShift_epigraphPoint, hy_eq]
        have hsub_eq : |(epigraphLast n y + lam') - epigraphLast n y| = lam' := by
          rw [add_sub_cancel_left, abs_of_pos hlam']
        rwa [hyl_eq, hy_eq, hsub_eq] at hv
      have hopen : IsOpen (strictEpigraph Ψ) := isOpen_strictEpigraph hΨ.continuous
      have hseg_diff : ∀ z ∈ segment ℝ xlam ylam, DifferentiableAt ℝ U z := fun z hz ↦ by
        have hzE := (norm_sub_le_infDist_frontier_on_segment_of_two_mul hΨ hx hy heq hmin.ge hz).1
        exact hU.differentiableAt (hopen.mem_nhds hzE)
      have hseg_fderiv : ∀ z ∈ segment ℝ xlam ylam,
          ‖fderiv ℝ U z‖ ≤ C₂ * ‖x - y‖ ^ (α - 1) := fun z hz ↦ by
        obtain ⟨hzE, hdist_z⟩ :=
          norm_sub_le_infDist_frontier_on_segment_of_two_mul hΨ hx hy heq hmin.ge hz
        have hrpow_z :
            Metric.infDist z (frontier (strictEpigraph Ψ)) ^ (α - 1) ≤ ‖x - y‖ ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos hnorm_pos hdist_z (sub_nonpos.mpr hα₁.le)
        calc
          ‖fderiv ℝ U z‖ = ‖∇ U z‖ := by
            rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
          _ ≤ C₂ * Metric.infDist z (frontier (strictEpigraph Ψ)) ^ (α - 1) := hgrad z hzE
          _ ≤ C₂ * ‖x - y‖ ^ (α - 1) := mul_le_mul_of_nonneg_left hrpow_z hC₂
      have hdist_seg : ‖ylam - xlam‖ ≤ ‖x - y‖ := by
        rw [← dist_eq_norm, ← sq_le_sq₀ dist_nonneg (norm_nonneg _),
          dist_sq_eq_dist_sq_epigraphProj_add_sq]
        dsimp only [xlam, ylam]
        rw [epigraphProj_verticalShift, epigraphProj_verticalShift, epigraphLast_verticalShift,
          epigraphLast_verticalShift, heq, sub_self, zero_pow two_ne_zero, add_zero, ← dist_eq_norm,
          dist_comm]
        exact (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (dist_epigraphProj_le n x y)
      have hseg_mv : |U xlam - U ylam| ≤ C₂ * ‖x - y‖ ^ α := by
        have hmv := (convex_segment xlam ylam).norm_image_sub_le_of_norm_fderiv_le hseg_diff
          hseg_fderiv (left_mem_segment ℝ xlam ylam) (right_mem_segment ℝ xlam ylam)
        rw [norm_sub_rev, Real.norm_eq_abs] at hmv
        calc
          |U xlam - U ylam| ≤ (C₂ * ‖x - y‖ ^ (α - 1)) * ‖ylam - xlam‖ := hmv
          _ ≤ (C₂ * ‖x - y‖ ^ (α - 1)) * ‖x - y‖ :=
              mul_le_mul_of_nonneg_left hdist_seg
                (mul_nonneg hC₂ (Real.rpow_nonneg hnorm_pos.le _))
          _ = C₂ * (‖x - y‖ ^ (α - 1) * ‖x - y‖) := by ring
          _ = C₂ * ‖x - y‖ ^ α := by
              rw [← Real.rpow_add_one hnorm_pos.ne' (α - 1), sub_add_cancel]
      have hrpow_lam : lam ^ α + lam' ^ α ≤ (4 * (L : ℝ) + 3) * ‖x - y‖ ^ α := by
        have h1 := hrpow hα₀ hα₁
        have hc : 2 * (1 + 2 * (L : ℝ)) + 1 = 4 * (L : ℝ) + 3 := by ring
        rwa [hc] at h1
      calc
        |U x - U y| = |(U x - U xlam) + (U xlam - U ylam) + (U ylam - U y)| := by ring_nf
        _ ≤ |U x - U xlam| + |U xlam - U ylam| + |U ylam - U y| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ C * lam ^ α + C₂ * ‖x - y‖ ^ α + C * lam' ^ α :=
            add_le_add (add_le_add hx_vert hseg_mv) hy_vert
        _ = C * (lam ^ α + lam' ^ α) + C₂ * ‖x - y‖ ^ α := by ring
        _ ≤ C * ((4 * (L : ℝ) + 3) * ‖x - y‖ ^ α) + C₂ * ‖x - y‖ ^ α := by
            gcongr
        _ = ((4 * (L : ℝ) + 3) * C + C₂) * ‖x - y‖ ^ α := by ring
  refine ⟨?_, hpt⟩
  refine (Metric.isGlobalHolderOn_iff_exists_real).mpr ⟨(4 * (L : ℝ) + 3) * C + C₂, hL, ?_⟩
  intro x hx y hy
  rw [dist_eq_norm]
  exact hpt x hx y hy

/-- **Part III global $\alpha$-H\"older estimate ($M$-bounded form)**: under the standing hypotheses
of the main theorem with uniform bound $|U(y)| \le M$ on $E_\Psi$, $U$ is globally
$\alpha$-H\"older on $E_\Psi$ with seminorm and pointwise constant at most
$\mathrm{partThreeConst}\ n\ L\ \alpha \cdot C$. -/
theorem partThree_global_holder {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    {M : ℝ} (hbound : ∀ y ∈ strictEpigraph Ψ, |U y| ≤ M)
    {C α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α) :
    Metric.IsGlobalHolderOn α U (strictEpigraph Ψ) ∧
      Metric.holderSeminormOn α U (strictEpigraph Ψ) ≤ partThreeConst n L α * C ∧
      ∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
        |U x - U y| ≤ (partThreeConst n L α * C) * ‖x - y‖ ^ α := by
  have hC : 0 ≤ C := nonneg_of_vertical_holder_normed (F := ℝ)
    (fun x' xN yN hxN hyN ↦ (Real.norm_eq_abs _).trans_le (hvert x' xN yN hxN hyN))
  have hdiff : DifferentiableOn ℝ U (strictEpigraph Ψ) :=
    hU.contDiffOn.differentiableOn two_ne_zero
  have hgrad : ∀ z ∈ strictEpigraph Ψ,
      ‖∇ U z‖ ≤ partTwoConst n L α * C * Metric.infDist z (frontier (strictEpigraph Ψ)) ^ (α - 1) :=
    fun z hz ↦ partTwo_gradient_bound hΨ hU hbound hα₀ hα₁ hvert hz
  obtain ⟨hglob, hpt⟩ :=
    partThree_global_holder_of_gradient_bound hΨ hdiff hα₀ hα₁ hgrad hvert
  have hpt' : ∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
      |U x - U y| ≤ (partThreeConst n L α * C) * ‖x - y‖ ^ α := by
    intro x hx y hy
    have h1 := hpt x hx y hy
    have hcoeff : (4 * (L : ℝ) + 3) * C + partTwoConst n L α * C = partThreeConst n L α * C := by
      rw [partThreeConst_def]
      ring
    rwa [hcoeff] at h1
  have hsem :
      Metric.holderSeminormOn α U (strictEpigraph Ψ) ≤ partThreeConst n L α * C := by
    rw [Metric.holderSeminormOn_le_iff hglob
      (mul_nonneg (partThreeConst_nonneg hα₁) hC)]
    intro x hx y hy
    rw [dist_eq_norm]
    exact hpt' x hx y hy
  exact ⟨hglob, hsem, hpt'⟩

/-- **Part III global $\alpha$-H\"older estimate (`BddAbove` form)**: under the standing hypotheses
of the main theorem for a bounded harmonic function $U$ on $E_\Psi$, $U$ is globally
$\alpha$-H\"older on $E_\Psi$ with seminorm and pointwise constant at most
$\mathrm{partThreeConst}\ n\ L\ \alpha \cdot C$. -/
theorem partThree_global_holder_of_bddAbove {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    (hbdd : BddAbove ((fun y ↦ |U y|) '' strictEpigraph Ψ))
    {C α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α) :
    Metric.IsGlobalHolderOn α U (strictEpigraph Ψ) ∧
      Metric.holderSeminormOn α U (strictEpigraph Ψ) ≤ partThreeConst n L α * C ∧
      ∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
        |U x - U y| ≤ (partThreeConst n L α * C) * ‖x - y‖ ^ α :=
  partThree_global_holder hΨ hU (fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩) hα₀ hα₁ hvert

end PartThree

/-! ### 2. Continuous and Global Hölder Extension to `closedEpigraph Ψ` -/

section EpigraphExtension

private lemma nonneg_of_global_holder_strictEpigraph {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : EuclideanSpace ℝ (Fin (n + 1)) → F} {K α : ℝ}
    (hhold : ∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
      ‖U x - U y‖ ≤ K * ‖x - y‖ ^ α) :
    0 ≤ K := by
  let x₀ : EuclideanSpace ℝ (Fin (n + 1)) := epigraphPoint n 0 (Ψ 0 + 1)
  let y₀ : EuclideanSpace ℝ (Fin (n + 1)) := epigraphPoint n 0 (Ψ 0 + 2)
  have hx₀ : x₀ ∈ strictEpigraph Ψ := by
    rw [epigraphPoint_mem_strictEpigraph_iff]
    linarith
  have hy₀ : y₀ ∈ strictEpigraph Ψ := by
    rw [epigraphPoint_mem_strictEpigraph_iff]
    linarith
  have hnorm : ‖x₀ - y₀‖ = 1 := by
    have hdiff : x₀ = verticalShift n y₀ (-1) := by
      apply epigraph_ext <;> simp [x₀, y₀]
      ring
    rw [hdiff, norm_verticalShift_sub, abs_neg, abs_one]
  have h0 := hhold x₀ hx₀ y₀ hy₀
  rw [hnorm, Real.one_rpow, mul_one] at h0
  exact (norm_nonneg _).trans h0

/-- **Continuous and global $\alpha$-H\"older extension to the closed epigraph**: for any continuous
$\Psi : \mathbb{R}^n \to \mathbb{R}$, $\alpha > 0$, and map $U$ into a complete normed additive
commutative group $F$ satisfying $\|U(x) - U(y)\| \le K\|x - y\|^\alpha$ on `strictEpigraph Ψ`,
the canonical limit extension `extendFrom (strictEpigraph Ψ) U` is continuous on `closedEpigraph Ψ`,
agrees with $U$ on `strictEpigraph Ψ`, and preserves the $\alpha$-H\"older bound with the same
constant $K$ on `closedEpigraph Ψ`. -/
theorem continuousOn_extendFrom_closedEpigraph_of_holder {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [CompleteSpace F]
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : Continuous Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → F} {K α : ℝ} (hα₀ : 0 < α)
    (hhold : ∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
      ‖U x - U y‖ ≤ K * ‖x - y‖ ^ α) :
    ContinuousOn (extendFrom (strictEpigraph Ψ) U) (closedEpigraph Ψ) ∧
      (∀ x ∈ strictEpigraph Ψ, extendFrom (strictEpigraph Ψ) U x = U x) ∧
      ∀ x ∈ closedEpigraph Ψ, ∀ y ∈ closedEpigraph Ψ,
        ‖extendFrom (strictEpigraph Ψ) U x - extendFrom (strictEpigraph Ψ) U y‖ ≤
          K * ‖x - y‖ ^ α := by
  have hK : 0 ≤ K := nonneg_of_global_holder_strictEpigraph hhold
  let Knn : ℝ≥0 := ⟨K, hK⟩
  let αnn : ℝ≥0 := ⟨α, hα₀.le⟩
  have hHoldOn : HolderOnWith Knn αnn U (strictEpigraph Ψ) := by
    intro x hx y hy
    have hKnn : ((Knn : ℝ≥0) : ENNReal) = ENNReal.ofReal K :=
      (ENNReal.ofReal_eq_coe_nnreal hK).symm
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) αnn.coe_nonneg, hKnn,
      ← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (hhold x hx y hy)
  have huc : UniformContinuousOn U (strictEpigraph Ψ) :=
    hHoldOn.uniformContinuousOn (NNReal.coe_pos.mp hα₀)
  have hcl : closedEpigraph Ψ = closure (strictEpigraph Ψ) :=
    (closure_strictEpigraph_eq_closedEpigraph hΨ).symm
  have hlim : ∀ x ∈ closedEpigraph Ψ,
      ∃ y : F, Tendsto U (𝓝[strictEpigraph Ψ] x) (𝓝 y) := by
    intro x hx
    have hxcl : x ∈ closure (strictEpigraph Ψ) := hcl ▸ hx
    have hnb : NeBot (𝓝[strictEpigraph Ψ] x) := mem_closure_iff_nhdsWithin_neBot.mp hxcl
    have hcauchy_x : Cauchy (𝓝[strictEpigraph Ψ] x) :=
      (cauchy_nhds (a := x)).mono' hnb nhdsWithin_le_nhds
    have hcauchy_U : Cauchy (Filter.map U (𝓝[strictEpigraph Ψ] x)) :=
      hcauchy_x.map_of_le huc inf_le_right
    exact CompleteSpace.complete hcauchy_U
  have hcont : ContinuousOn (extendFrom (strictEpigraph Ψ) U) (closedEpigraph Ψ) :=
    continuousOn_extendFrom hcl.subset hlim
  have hext : ∀ x ∈ strictEpigraph Ψ, extendFrom (strictEpigraph Ψ) U x = U x :=
    extendFrom_extends huc.continuousOn
  have hclosed_hold : ∀ x ∈ closedEpigraph Ψ, ∀ y ∈ closedEpigraph Ψ,
      ‖extendFrom (strictEpigraph Ψ) U x - extendFrom (strictEpigraph Ψ) U y‖ ≤
        K * ‖x - y‖ ^ α := by
    intro x hx y hy
    have hxcl : x ∈ closure (strictEpigraph Ψ) := hcl ▸ hx
    have hycl : y ∈ closure (strictEpigraph Ψ) := hcl ▸ hy
    have hnbx : NeBot (𝓝[strictEpigraph Ψ] x) := mem_closure_iff_nhdsWithin_neBot.mp hxcl
    have hnby : NeBot (𝓝[strictEpigraph Ψ] y) := mem_closure_iff_nhdsWithin_neBot.mp hycl
    have htx : Tendsto U (𝓝[strictEpigraph Ψ] x) (𝓝 (extendFrom (strictEpigraph Ψ) U x)) :=
      tendsto_extendFrom (hlim x hx)
    have hty : Tendsto U (𝓝[strictEpigraph Ψ] y) (𝓝 (extendFrom (strictEpigraph Ψ) U y)) :=
      tendsto_extendFrom (hlim y hy)
    let ℱ : Filter (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :=
      (𝓝[strictEpigraph Ψ] x) ×ˢ (𝓝[strictEpigraph Ψ] y)
    have hℱ : NeBot ℱ := prod_neBot.mpr ⟨hnbx, hnby⟩
    have hlhs :
        Tendsto (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
            ‖U p.1 - U p.2‖)
          ℱ (𝓝 ‖extendFrom (strictEpigraph Ψ) U x - extendFrom (strictEpigraph Ψ) U y‖) :=
      ((htx.comp tendsto_fst).sub (hty.comp tendsto_snd)).norm
    have htx_id : Tendsto id (𝓝[strictEpigraph Ψ] x) (𝓝 x) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hty_id : Tendsto id (𝓝[strictEpigraph Ψ] y) (𝓝 y) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hrhs :
        Tendsto (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
            K * ‖p.1 - p.2‖ ^ α)
          ℱ (𝓝 (K * ‖x - y‖ ^ α)) := by
      have hdiff :
          Tendsto (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
              ‖p.1 - p.2‖)
            ℱ (𝓝 ‖x - y‖) :=
        ((htx_id.comp tendsto_fst).sub (hty_id.comp tendsto_snd)).norm
      have hrpow_cont : Continuous (fun t : ℝ ↦ t ^ α) :=
        Real.continuous_rpow_const hα₀.le
      exact (hrpow_cont.tendsto ‖x - y‖ |>.comp hdiff).const_mul K
    have hev : ∀ᶠ p in ℱ,
        ‖U p.1 - U p.2‖ ≤ K * ‖p.1 - p.2‖ ^ α := by
      filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
      exact hhold p.1 hp.1 p.2 hp.2
    exact le_of_tendsto_of_tendsto hlhs hrhs hev
  exact ⟨hcont, hext, hclosed_hold⟩

/-- **Real-valued continuous and global $\alpha$-H\"older extension to `closedEpigraph Ψ`**:
specialization of `continuousOn_extendFrom_closedEpigraph_of_holder` to $F = \mathbb{R}$. -/
theorem epigraph_continuous_extension_of_holder {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : Continuous Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {K α : ℝ} (hα₀ : 0 < α)
    (hhold : ∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
      |U x - U y| ≤ K * ‖x - y‖ ^ α) :
    ContinuousOn (extendFrom (strictEpigraph Ψ) U) (closedEpigraph Ψ) ∧
      (∀ x ∈ strictEpigraph Ψ, extendFrom (strictEpigraph Ψ) U x = U x) ∧
      ∀ x ∈ closedEpigraph Ψ, ∀ y ∈ closedEpigraph Ψ,
        |extendFrom (strictEpigraph Ψ) U x - extendFrom (strictEpigraph Ψ) U y| ≤
          K * ‖x - y‖ ^ α := by
  have hres := continuousOn_extendFrom_closedEpigraph_of_holder hΨ hα₀
    (fun x hx y hy ↦ (Real.norm_eq_abs _).trans_le (hhold x hx y hy))
  refine ⟨hres.1, hres.2.1, fun x hx y hy ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using hres.2.2 x hx y hy

end EpigraphExtension

/-! ### 3. Main Theorem (Theorem 1.1) and Remark 2.4 Alternative Derivation -/

section MainTheorem

/-- **Main theorem ($M$-bounded explicit-constant form)**: if $\Psi : \mathbb{R}^n \to \mathbb{R}$
is $L$-Lipschitz, $U : \mathbb{R}^{n+1} \to \mathbb{R}$ is harmonic and bounded by $M$ on
`strictEpigraph Ψ`, and $U$ is uniformly $\alpha$-H\"older ($\alpha \in (0, 1)$) along vertical
lines with constant $C$, then $U$ satisfies the explicit Part I vertical derivative bound, Part II
gradient bound, Part III global $\alpha$-H\"older bound, and continuous $\alpha$-H\"older
extension to `closedEpigraph Ψ` with constants linear in $C$. -/
theorem main_theorem_of_le {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    {M : ℝ} (hbound : ∀ y ∈ strictEpigraph Ψ, |U y| ≤ M)
    {C α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α) :
    (∀ x ∈ strictEpigraph Ψ,
      |fderiv ℝ U x (verticalUnitVec n)| ≤
        (partOneConst n * C) *
          Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1)) ∧
    (∀ x ∈ strictEpigraph Ψ,
      ‖∇ U x‖ ≤
        (partTwoConst n L α * C) *
          Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1)) ∧
    (Metric.IsGlobalHolderOn α U (strictEpigraph Ψ) ∧
      ∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
        |U x - U y| ≤ (partThreeConst n L α * C) * ‖x - y‖ ^ α) ∧
    (ContinuousOn (extendFrom (strictEpigraph Ψ) U) (closedEpigraph Ψ) ∧
      (∀ x ∈ strictEpigraph Ψ, extendFrom (strictEpigraph Ψ) U x = U x) ∧
      ∀ x ∈ closedEpigraph Ψ, ∀ y ∈ closedEpigraph Ψ,
        |extendFrom (strictEpigraph Ψ) U x - extendFrom (strictEpigraph Ψ) U y| ≤
          (partThreeConst n L α * C) * ‖x - y‖ ^ α) := by
  obtain ⟨hglob, _, hpt⟩ := partThree_global_holder hΨ hU hbound hα₀ hα₁ hvert
  exact ⟨fun _ hx ↦ partOne_vertical_deriv_bound hΨ hU hbound hα₀ hα₁ hvert hx,
    fun _ hx ↦ partTwo_gradient_bound hΨ hU hbound hα₀ hα₁ hvert hx,
    ⟨hglob, hpt⟩,
    epigraph_continuous_extension_of_holder hΨ.continuous hα₀ hpt⟩

/-- **Main theorem (`BddAbove` explicit-constant form)**: for any $L$-Lipschitz $\Psi$, bounded
harmonic $U$ on `strictEpigraph Ψ`, and vertical $\alpha$-H\"older constant $C$ ($\alpha \in
(0, 1)$), all four conclusions of Theorem 1.1 hold with explicit linear constants
`partOneConst n * C`, `partTwoConst n L α * C`, and `partThreeConst n L α * C`. -/
theorem main_theorem_explicit {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    (hbdd : BddAbove ((fun y ↦ |U y|) '' strictEpigraph Ψ))
    {C α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α) :
    (∀ x ∈ strictEpigraph Ψ,
      |fderiv ℝ U x (verticalUnitVec n)| ≤
        (partOneConst n * C) *
          Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1)) ∧
    (∀ x ∈ strictEpigraph Ψ,
      ‖∇ U x‖ ≤
        (partTwoConst n L α * C) *
          Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1)) ∧
    (Metric.IsGlobalHolderOn α U (strictEpigraph Ψ) ∧
      ∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
        |U x - U y| ≤ (partThreeConst n L α * C) * ‖x - y‖ ^ α) ∧
    (ContinuousOn (extendFrom (strictEpigraph Ψ) U) (closedEpigraph Ψ) ∧
      (∀ x ∈ strictEpigraph Ψ, extendFrom (strictEpigraph Ψ) U x = U x) ∧
      ∀ x ∈ closedEpigraph Ψ, ∀ y ∈ closedEpigraph Ψ,
        |extendFrom (strictEpigraph Ψ) U x - extendFrom (strictEpigraph Ψ) U y| ≤
          (partThreeConst n L α * C) * ‖x - y‖ ^ α) :=
  main_theorem_of_le hΨ hU (fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩) hα₀ hα₁ hvert

/-- **The main theorem**: given $n \in \mathbb{N}$, $L \ge 0$, and $\alpha \in (0, 1)$, there exist
universal constants $A_1, A_2, A_3 \ge 0$ (independent of $\Psi$, $U$, its uniform bound, and $C$)
such that for every $L$-Lipschitz $\Psi : \mathbb{R}^n \to \mathbb{R}$, bounded real-valued
harmonic function $U$ on `strictEpigraph Ψ`, and vertical $\alpha$-H\"older constant $C$:
1. $|D U(x)(\mathbf{e}_{n+1})| \le (A_1 C)\,\mathrm{dist}(x, \partial E_\Psi)^{\alpha - 1}$ on
   $E_\Psi$;
2. $\|\nabla U(x)\| \le (A_2 C)\,\mathrm{dist}(x, \partial E_\Psi)^{\alpha - 1}$ on $E_\Psi$;
3. $U$ is globally $\alpha$-H\"older on $E_\Psi$ with $|U(x) - U(y)| \le (A_3 C)\|x - y\|^\alpha$;
4. $U$ admits a continuous and $(A_3 C)$-$\alpha$-H\"older extension to `closedEpigraph Ψ`. -/
theorem main_theorem {n : ℕ} (L : ℝ≥0) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ A₁ ≥ 0, ∃ A₂ ≥ 0, ∃ A₃ ≥ 0,
      ∀ {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}, LipschitzWith L Ψ →
        ∀ (U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
          HarmonicOnNhd U (strictEpigraph Ψ) →
          BddAbove ((fun y ↦ |U y|) '' strictEpigraph Ψ) →
          ∀ (C : ℝ),
            (∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
              Ψ x' < xN → Ψ x' < yN →
                |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α) →
            (∀ x ∈ strictEpigraph Ψ,
              |fderiv ℝ U x (verticalUnitVec n)| ≤
                (A₁ * C) * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1)) ∧
            (∀ x ∈ strictEpigraph Ψ,
              ‖∇ U x‖ ≤
                (A₂ * C) * Metric.infDist x (frontier (strictEpigraph Ψ)) ^ (α - 1)) ∧
            (Metric.IsGlobalHolderOn α U (strictEpigraph Ψ) ∧
              ∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
                |U x - U y| ≤ (A₃ * C) * ‖x - y‖ ^ α) ∧
            (∃ Utilde : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
              ContinuousOn Utilde (closedEpigraph Ψ) ∧
              (∀ x ∈ strictEpigraph Ψ, Utilde x = U x) ∧
              ∀ x ∈ closedEpigraph Ψ, ∀ y ∈ closedEpigraph Ψ,
                |Utilde x - Utilde y| ≤ (A₃ * C) * ‖x - y‖ ^ α) := by
  refine ⟨partOneConst n, partOneConst_nonneg n, partTwoConst n L α, partTwoConst_nonneg hα₁,
    partThreeConst n L α, partThreeConst_nonneg hα₁, ?_⟩
  intro Ψ hΨ U hU hbdd C hvert
  obtain ⟨h1, h2, h3, h4⟩ := main_theorem_explicit hΨ hU hbdd hα₀ hα₁ hvert
  exact ⟨h1, h2, h3, extendFrom (strictEpigraph Ψ) U, h4⟩

/-- Alternative Part III proportionality constant
$\bigl((\cos(\arctan L))^{\alpha - 1}(4L + 3)/\alpha + 1\bigr)\,
\mathrm{partTwoConst}\ n\ L\ \alpha$,
arising from the Gehring--Martio $\mathrm{Lip}_\alpha$-extension domain curve bound. -/
noncomputable def partThreeExtensionConst (n : ℕ) (L : ℝ≥0) (α : ℝ) : ℝ :=
  (((Real.cos (Real.arctan (L : ℝ))) ^ (α - 1) / α) * (4 * (L : ℝ) + 3) + 1) *
    partTwoConst n L α

/-- Defining formula for `partThreeExtensionConst`. -/
theorem partThreeExtensionConst_def (n : ℕ) (L : ℝ≥0) (α : ℝ) :
    partThreeExtensionConst n L α =
      (((Real.cos (Real.arctan (L : ℝ))) ^ (α - 1) / α) * (4 * (L : ℝ) + 3) + 1) *
        partTwoConst n L α := by
  rw [partThreeExtensionConst]

/-- Positivity of `partThreeExtensionConst n L α` for `0 < α < 1`. -/
theorem partThreeExtensionConst_pos {n : ℕ} {L : ℝ≥0} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 < partThreeExtensionConst n L α := by
  rw [partThreeExtensionConst_def]
  have hcos : 0 < Real.cos (Real.arctan (L : ℝ)) := Real.cos_arctan_pos _
  have hpow : 0 < Real.cos (Real.arctan (L : ℝ)) ^ (α - 1) := Real.rpow_pos_of_pos hcos (α - 1)
  have hL : 0 < 4 * (L : ℝ) + 3 := by linarith [L.coe_nonneg]
  have h2 : 0 < partTwoConst n L α := partTwoConst_pos hα₁
  positivity

/-- Nonnegativity of `partThreeExtensionConst n L α` for `0 < α < 1`. -/
theorem partThreeExtensionConst_nonneg {n : ℕ} {L : ℝ≥0} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 ≤ partThreeExtensionConst n L α :=
  (partThreeExtensionConst_pos hα₀ hα₁).le

/-- **Alternative derivation via $\mathrm{Lip}_\alpha$-extension domains**: combining the Part II
gradient bound with `strictEpigraph_gradient_bound_to_global_holder` yields global
$\alpha$-H\"older continuity on `strictEpigraph Ψ` and continuous $\alpha$-H\"older extension to
`closedEpigraph Ψ` with explicit linear constant `partThreeExtensionConst n L α * C`. -/
theorem main_theorem_via_extensionDomain {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    (hbdd : BddAbove ((fun y ↦ |U y|) '' strictEpigraph Ψ))
    {C α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hvert : ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α) :
    Metric.IsGlobalHolderOn α U (strictEpigraph Ψ) ∧
      (∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
        |U x - U y| ≤ (partThreeExtensionConst n L α * C) * ‖x - y‖ ^ α) ∧
      ContinuousOn (extendFrom (strictEpigraph Ψ) U) (closedEpigraph Ψ) ∧
      (∀ x ∈ strictEpigraph Ψ, extendFrom (strictEpigraph Ψ) U x = U x) ∧
      ∀ x ∈ closedEpigraph Ψ, ∀ y ∈ closedEpigraph Ψ,
        |extendFrom (strictEpigraph Ψ) U x - extendFrom (strictEpigraph Ψ) U y| ≤
          (partThreeExtensionConst n L α * C) * ‖x - y‖ ^ α := by
  have hdiff : DifferentiableOn ℝ U (strictEpigraph Ψ) :=
    hU.contDiffOn.differentiableOn two_ne_zero
  have hgrad : ∀ z ∈ strictEpigraph Ψ,
      ‖∇ U z‖ ≤ partTwoConst n L α * C * Metric.infDist z (frontier (strictEpigraph Ψ)) ^ (α - 1) :=
    fun z hz ↦ partTwo_gradient_bound_of_bddAbove hΨ hU hbdd hα₀ hα₁ hvert hz
  obtain ⟨hglob, hdist_pt⟩ :=
    strictEpigraph_gradient_bound_to_global_holder hΨ hα₀ hα₁ hdiff hgrad
  have hpt : ∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
      |U x - U y| ≤ (partThreeExtensionConst n L α * C) * ‖x - y‖ ^ α := by
    intro x hx y hy
    have h1 := hdist_pt x hx y hy
    rw [dist_eq_norm] at h1
    have hcoeff :
        (((Real.cos (Real.arctan (L : ℝ))) ^ (α - 1) / α) * (4 * (L : ℝ) + 3) + 1) *
            (partTwoConst n L α * C) =
          partThreeExtensionConst n L α * C := by
      rw [partThreeExtensionConst_def]
      ring
    rwa [hcoeff] at h1
  obtain ⟨hcont, hext, hcl_hold⟩ :=
    epigraph_continuous_extension_of_holder hΨ.continuous hα₀ hpt
  exact ⟨hglob, hpt, hcont, hext, hcl_hold⟩

end MainTheorem

/-! ### 4. Abstract `(a) ↔ (b)` Equivalence -/

section Equivalence

private lemma dist_epigraphPoint_same_proj (n : ℕ) (x' : EuclideanSpace ℝ (Fin n))
    (xN yN : ℝ) :
    ‖epigraphPoint n x' xN - epigraphPoint n x' yN‖ = |xN - yN| := by
  have heq : epigraphPoint n x' xN = verticalShift n (epigraphPoint n x' yN) (xN - yN) := by
    rw [verticalShift_epigraphPoint, add_sub_cancel]
  rw [heq, norm_verticalShift_sub]

/-- Global $\alpha$-H\"older continuity on `strictEpigraph Ψ` implies vertical $\alpha$-H\"older
continuity with the same constant. -/
theorem vertical_holder_of_global_holder_normed {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : EuclideanSpace ℝ (Fin (n + 1)) → F} {Ctilde α : ℝ}
    (hglob : ∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
      ‖U x - U y‖ ≤ Ctilde * ‖x - y‖ ^ α) :
    ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        ‖U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)‖ ≤ Ctilde * |xN - yN| ^ α := by
  intro x' xN yN hxN hyN
  have hx_mem : epigraphPoint n x' xN ∈ strictEpigraph Ψ :=
    (epigraphPoint_mem_strictEpigraph_iff Ψ x' xN).mpr hxN
  have hy_mem : epigraphPoint n x' yN ∈ strictEpigraph Ψ :=
    (epigraphPoint_mem_strictEpigraph_iff Ψ x' yN).mpr hyN
  have h1 := hglob _ hx_mem _ hy_mem
  rwa [dist_epigraphPoint_same_proj] at h1

/-- **Equivalence between global and vertical $\alpha$-H\"older continuity (`IsGlobalHolderOn`
form)**: for an $L$-Lipschitz function $\Psi$, a bounded harmonic function $U$ on
`strictEpigraph Ψ`, and $\alpha \in (0, 1)$, $U$ is uniformly $\alpha$-H\"older along vertical lines
if and only if `Metric.IsGlobalHolderOn α U (strictEpigraph Ψ)`. -/
theorem harmonic_holder_iff_vertical_holder {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    (hbdd : BddAbove ((fun y ↦ |U y|) '' strictEpigraph Ψ))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (∃ C : ℝ, ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
      Ψ x' < xN → Ψ x' < yN →
        |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α) ↔
      Metric.IsGlobalHolderOn α U (strictEpigraph Ψ) := by
  constructor
  · rintro ⟨C, hvert⟩
    exact (partThree_global_holder_of_bddAbove hΨ hU hbdd hα₀ hα₁ hvert).1
  · intro hglob
    obtain ⟨Ctilde, _, hbound⟩ := Metric.isGlobalHolderOn_iff_exists_real.mp hglob
    refine ⟨Ctilde, fun x' xN yN hxN hyN ↦ ?_⟩
    exact (Real.norm_eq_abs _).symm.trans_le
      (vertical_holder_of_global_holder_normed (F := ℝ)
        (fun x hx y hy ↦ (Real.norm_eq_abs _).trans_le
          ((hbound x hx y hy).trans_eq (by rw [dist_eq_norm])))
        x' xN yN hxN hyN)

/-- **Equivalence between global and vertical $\alpha$-H\"older continuity with explicit linear
constant dependence**: for an $L$-Lipschitz $\Psi$, bounded harmonic $U$ on `strictEpigraph Ψ`, and
$\alpha \in (0, 1)$, condition `(a)` (vertical $\alpha$-H\"older continuity with some constant $C$)
holds if and only if condition `(b)` (global $\alpha$-H\"older continuity with some constant
$\tilde{C}$) holds, and every vertical constant $C$ yields the global constant
$\tilde{C} = \mathrm{partThreeConst}\ n\ L\ \alpha \cdot C$. -/
theorem harmonic_holder_iff_vertical_holder_linear {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hU : HarmonicOnNhd U (strictEpigraph Ψ))
    (hbdd : BddAbove ((fun y ↦ |U y|) '' strictEpigraph Ψ))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ((∃ C : ℝ, ∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
        Ψ x' < xN → Ψ x' < yN →
          |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α) ↔
      (∃ Ctilde : ℝ, ∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
        |U x - U y| ≤ Ctilde * ‖x - y‖ ^ α)) ∧
      ∀ C : ℝ,
        (∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
          Ψ x' < xN → Ψ x' < yN →
            |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α) →
        ∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
          |U x - U y| ≤ (partThreeConst n L α * C) * ‖x - y‖ ^ α := by
  have hlin : ∀ C : ℝ,
      (∀ (x' : EuclideanSpace ℝ (Fin n)) (xN yN : ℝ),
        Ψ x' < xN → Ψ x' < yN →
          |U (epigraphPoint n x' xN) - U (epigraphPoint n x' yN)| ≤ C * |xN - yN| ^ α) →
      ∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
        |U x - U y| ≤ (partThreeConst n L α * C) * ‖x - y‖ ^ α := fun C hvert ↦
    (partThree_global_holder_of_bddAbove hΨ hU hbdd hα₀ hα₁ hvert).2.2
  refine ⟨⟨?_, ?_⟩, hlin⟩
  · rintro ⟨C, hvert⟩
    exact ⟨partThreeConst n L α * C, hlin C hvert⟩
  · rintro ⟨Ctilde, hglob⟩
    refine ⟨Ctilde, fun x' xN yN hxN hyN ↦ ?_⟩
    exact (Real.norm_eq_abs _).symm.trans_le
      (vertical_holder_of_global_holder_normed (F := ℝ)
        (fun x hx y hy ↦ (Real.norm_eq_abs _).trans_le (hglob x hx y hy))
        x' xN yN hxN hyN)

end Equivalence

end Papers.arxiv_2507_14511

end
