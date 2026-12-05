module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Białożyt, "Medial Axis in
   Pseudo-Euclidean Spaces", arXiv:2502.06746, https://arxiv.org/abs/2502.06746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06746.NormalSets
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
import PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Continuity, Differentiability, Clarke Subdifferential, and Localization of `pseudoDistSq`

Formalizes Section 3 (`L198-266`) of Adam Białożyt, *Medial Axis in Pseudo-Euclidean Spaces*
(`arXiv:2502.06746v1`) under standard Lean axioms:

1. **Corollary 3.7 (`L198-206`)**: boundedness below of `Q(· - a)` on $X$
   (`bddBelow_pseudoQuad_image`) and continuity of `pseudoDistSq X` (`continuous_pseudoDistSq`).
2. **Theorem 3.8 (`\label{gradient rho}`, `L210-237`)**: local Lipschitzness of `pseudoDistSq X`
   (`isLocallyLipschitzAt_pseudoDistSq`, `locallyLipschitz_pseudoDistSq`), Fréchet derivative at
   differentiable points (`fderiv_pseudoDistSq_of_differentiableAt`), differentiability and
   gradient formula outside `medialAxis X` (`hasFDerivAt_pseudoDistSq_of_notMem_medialAxis`,
   `hasGradientAt_pseudoDistSq_of_notMem_medialAxis`,
   `gradient_pseudoDistSq_of_notMem_medialAxis`), and $C^1$ regularity on
   `(closure (medialAxis X))ᶜ` (`contDiffOn_pseudoDistSq_compl_closure_medialAxis`).
3. **Corollary 3.9 (`L241-246`)**: closest-point recovery outside `medialAxis X`
   (`closestPoint_eq_sub_half_sigOp_gradient`,
   `closestPoints_eq_singleton_sub_half_sigOp_gradient`).
4. **Theorem 3.10 (`L248-256`)**: exact Clarke generalized gradient formula
   (`clarkeSubdiff_pseudoDistSq_eq`, `clarkeGradSubdiff_pseudoDistSq_eq`), medial-axis
   characterizations (`mem_medialAxis_iff_nontrivial_clarkeSubdiff`,
   `mem_medialAxis_iff_ncard_clarkeSubdiff_ne_one`, `mem_medialAxis_iff_not_differentiableAt`),
   zero-gradient characterization (`gradient_pseudoDistSq_eq_zero_iff`,
   `differentiableAt_and_gradient_pseudoDistSq_eq_zero_iff`), and continuity of `gradient` on
   `(medialAxis X)ᶜ` (`continuousOn_gradient_pseudoDistSq`).
5. **Question 3.11 (`L258-260`)**: `halfspaceMedialAxisNonemptyQuestion`.
6. **Repaired Lemma 3.12 (`L262-265`)**: `pseudoDistSq_eq_inf_pieces_near`.

## Formalization Notes

- `main.tex:262-265` (Lemma 3.12): omits the assumption $L < 1$ (required since for $L = 1$
  Example 3.6 has $\rho(\cdot, X) = -\infty$ off $V$ near $x_0 = (0, -1, 0) \in V \setminus X$).
-/

public section

namespace Papers.arxiv_2502_06746

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### Auxiliary Lemmas on `pseudoDistSq`, `pseudoInnerCLM`, and `sigOp` -/

section Helpers

private lemma isPseudoLipschitz_mono_subset {l p : ℕ} {L : ℝ} {X Y : Set (PseudoEuclid l p)}
    (hXY : Y ⊆ X) (hXL : IsPseudoLipschitz L X) : IsPseudoLipschitz L Y :=
  isPseudoLipschitz_iff.mpr ⟨(isPseudoLipschitz_iff.mp hXL).1, fun _ _ hx hy ↦
    (isPseudoLipschitz_iff.mp hXL).2 (hXY hx) (hXY hy)⟩

private lemma bddBelow_pseudoQuad_image_of_mem_closestPoints {l p : ℕ}
    {X : Set (PseudoEuclid l p)} {a y : PseudoEuclid l p} (hy : y ∈ closestPoints X a) :
    BddBelow ((fun q ↦ pseudoQuad l p (q - a)) '' X) :=
  ⟨pseudoQuad l p (y - a), by
    rintro _ ⟨q, hq, rfl⟩
    exact (mem_closestPoints_iff.mp hy).2 q hq⟩

private lemma pseudoDistSq_eq_pseudoQuad_of_mem_closestPoints {l p : ℕ}
    {X : Set (PseudoEuclid l p)} {a y : PseudoEuclid l p} (hy : y ∈ closestPoints X a) :
    pseudoDistSq X a = pseudoQuad l p (y - a) :=
  ((mem_closestPoints_iff_pseudoDistSq (closestPoints_subset X a hy)
    (bddBelow_pseudoQuad_image_of_mem_closestPoints hy)).mp hy).symm

private lemma two_smul_pseudoInnerCLM_eq_innerSL {l p : ℕ} (z : PseudoEuclid l p) :
    (2 : ℝ) • pseudoInnerCLM l p z = innerSL ℝ ((2 : ℝ) • sigOp l p z) := by
  rw [pseudoInnerCLM_eq_innerSL_sigOp, map_smul]

private lemma toDual_eq_innerSL {l p : ℕ} (g : PseudoEuclid l p) :
    InnerProductSpace.toDual ℝ (PseudoEuclid l p) g = innerSL ℝ g := by
  ext v; rfl

private lemma injective_two_smul_pseudoInnerCLM_sub {l p : ℕ} (x : PseudoEuclid l p) :
    Function.Injective (fun y : PseudoEuclid l p ↦ (2 : ℝ) • pseudoInnerCLM l p (x - y)) := by
  intro y₁ y₂ hy
  have h1 : pseudoInnerCLM l p (x - y₁) = pseudoInnerCLM l p (x - y₂) := by
    have := congrArg ((2 : ℝ)⁻¹ • ·) hy
    simpa [smul_smul] using this
  have h2 : x - y₁ = x - y₂ := pseudoInnerCLM_inj l p h1
  exact sub_right_injective h2

private lemma pseudoQuad_sub_sub_pseudoQuad_sub {l p : ℕ} (y a b : PseudoEuclid l p) :
    pseudoQuad l p (y - b) - pseudoQuad l p (y - a) =
      pseudoInner l p ((2 : ℝ) • y - a - b) (a - b) := by
  simp only [pseudoQuad_apply, pseudoInner_sub_left, pseudoInner_sub_right,
    pseudoInner_smul_left]
  rw [pseudoInner_comm l p b y, pseudoInner_comm l p a y, pseudoInner_comm l p b a]
  ring

private lemma exists_lipschitzOnWith_pseudoDistSq_ball {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hXne : X.Nonempty)
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) (x₀ : PseudoEuclid l p) :
    ∃ K : ℝ≥0, ∃ r > 0, LipschitzOnWith K (pseudoDistSq X) (Metric.ball x₀ r) := by
  obtain ⟨U, hU, R, hR⟩ := exists_nhds_ball_closestPoints hXne hLip hL x₀
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let C : ℝ := 2 * max R 0 + 2 * (‖x₀‖ + r)
  have hC : 0 ≤ C := by positivity
  refine ⟨⟨C, hC⟩, r, hr, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  have hstep : ∀ u v : PseudoEuclid l p,
      u ∈ Metric.ball x₀ r → v ∈ Metric.ball x₀ r →
        pseudoDistSq X v - pseudoDistSq X u ≤ C * ‖u - v‖ := by
    intro u v hu hv
    obtain ⟨yu, hyu⟩ := nonempty_closestPoints_of_isPseudoLipschitz hXc hXne hLip hL u
    have hyuR : ‖yu‖ ≤ R := hR u (hball hu) yu hyu
    have hbdd : BddBelow ((fun q ↦ pseudoQuad l p (q - v)) '' X) := by
      obtain ⟨yv, hyv⟩ := nonempty_closestPoints_of_isPseudoLipschitz hXc hXne hLip hL v
      exact bddBelow_pseudoQuad_image_of_mem_closestPoints hyv
    have hle1 : pseudoDistSq X v ≤ pseudoQuad l p (yu - v) :=
      pseudoDistSq_le_of_mem (closestPoints_subset X u hyu) hbdd
    have heq2 : pseudoDistSq X u = pseudoQuad l p (yu - u) :=
      pseudoDistSq_eq_pseudoQuad_of_mem_closestPoints hyu
    have hquad : pseudoQuad l p (yu - v) - pseudoQuad l p (yu - u) =
        pseudoInner l p ((2 : ℝ) • yu - u - v) (u - v) :=
      pseudoQuad_sub_sub_pseudoQuad_sub yu u v
    have hu_norm : ‖u‖ ≤ ‖x₀‖ + r := by
      have hu' : ‖u - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hu
      simpa [sub_add_cancel] using (norm_add_le (u - x₀) x₀).trans (by linarith)
    have hv_norm : ‖v‖ ≤ ‖x₀‖ + r := by
      have hv' : ‖v - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hv
      simpa [sub_add_cancel] using (norm_add_le (v - x₀) x₀).trans (by linarith)
    have hvec_norm : ‖(2 : ℝ) • yu - u - v‖ ≤ C := by
      calc ‖(2 : ℝ) • yu - u - v‖
          ≤ ‖(2 : ℝ) • yu‖ + ‖u‖ + ‖v‖ := by
            refine (norm_sub_le ((2 : ℝ) • yu - u) v).trans ?_
            exact add_le_add (norm_sub_le _ _) le_rfl
        _ = 2 * ‖yu‖ + ‖u‖ + ‖v‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ ≤ 2 * max R 0 + (‖x₀‖ + r) + (‖x₀‖ + r) := by
            linarith [le_max_left R 0]
        _ = C := by dsimp [C]; ring
    have hin : pseudoInner l p ((2 : ℝ) • yu - u - v) (u - v) ≤ C * ‖u - v‖ :=
      ((le_abs_self _).trans (abs_pseudoInner_le_norm l p _ _)).trans
        (mul_le_mul_of_nonneg_right hvec_norm (norm_nonneg _))
    linarith
  have h1 := hstep b a hb ha
  have h2 := hstep a b ha hb
  rw [norm_sub_rev b a] at h1
  rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  change _ ≤ C * ‖a - b‖ ∧ _ ≤ C * ‖a - b‖
  exact ⟨by linarith, by linarith⟩

end Helpers

/-! ### Corollary 3.7: Boundedness Below and Continuity of `pseudoDistSq` (`L198-206`) -/

section Corollary37

/-- Corollary 3.7 (boundedness below): for any $L$-pseudo-Lipschitz set $X$ with $L < 1$ and any
$a \in \mathbb{R}_{(l,p)}$, the values $\{Q(x - a) \mid x \in X\}$ are bounded below. -/
theorem bddBelow_pseudoQuad_image {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)}
    (hXL : IsPseudoLipschitz L X) (hL : L < 1) (a : PseudoEuclid l p) :
    BddBelow ((fun y ↦ pseudoQuad l p (y - a)) '' X) := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · rw [image_empty]
    exact bddBelow_empty
  · have hL0 : 0 ≤ L := (isPseudoLipschitz_iff.mp hXL).1
    have hc₁ : 0 < 1 - L ^ 2 := by nlinarith
    let c₂ : ℝ := 2 * (1 + L) * ‖a - b‖
    refine ⟨-(c₂ ^ 2) / (4 * (1 - L ^ 2)) - ‖a - b‖ ^ 2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hcoer := coercive_pseudoQuad_of_isPseudoLipschitz hXL hb a 0
      (Metric.mem_closedBall_self le_rfl) hx
    rw [zero_add] at hcoer
    let t : ℝ := leftNorm l p (x - b)
    have hsq : 0 ≤ (2 * (1 - L ^ 2) * t - c₂) ^ 2 := sq_nonneg _
    have hquad : -(c₂ ^ 2) ≤ 4 * (1 - L ^ 2) * ((1 - L ^ 2) * t ^ 2 - c₂ * t) := by
      linarith
    have hdiv : -(c₂ ^ 2) / (4 * (1 - L ^ 2)) ≤ (1 - L ^ 2) * t ^ 2 - c₂ * t :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    dsimp [t, c₂] at hdiv
    linarith

/-- Corollary 3.7 (`main.tex:198-206`): for a nonempty closed $L$-pseudo-Lipschitz set $X$ with
$L < 1$, $\rho(\cdot, X)$ is continuous on $\mathbb{R}_{(l,p)}$. -/
theorem continuous_pseudoDistSq {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)}
    (hXc : IsClosed X) (hXne : X.Nonempty) (hXL : IsPseudoLipschitz L X) (hL : L < 1) :
    Continuous (pseudoDistSq X) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨K, r, hr, hlip⟩ := exists_lipschitzOnWith_pseudoDistSq_ball hXc hXne hXL hL x₀
  exact hlip.continuousOn.continuousAt (Metric.ball_mem_nhds x₀ hr)

end Corollary37

/-! ### Theorem 3.8: Local Lipschitzness, Differentiability, and `C^1` Smoothness (`L210-237`) -/

section GradientPseudoDistSq

/-- Theorem 3.8 (local Lipschitzness at a point): `pseudoDistSq X` is locally Lipschitz at every
$x \in \mathbb{R}_{(l,p)}$. -/
theorem isLocallyLipschitzAt_pseudoDistSq {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)}
    (hXc : IsClosed X) (hXne : X.Nonempty) (hLip : IsPseudoLipschitz L X) (hL : L < 1)
    (x : PseudoEuclid l p) :
    VariationalAnalysis.IsLocallyLipschitzAt (pseudoDistSq X) x := by
  obtain ⟨K, r, hr, hlip⟩ := exists_lipschitzOnWith_pseudoDistSq_ball hXc hXne hLip hL x
  exact ⟨(K : ℝ), VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr
    ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, hlip⟩⟩

/-- Theorem 3.8 (global local Lipschitzness): `pseudoDistSq X` is `LocallyLipschitz`. -/
theorem locallyLipschitz_pseudoDistSq {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)}
    (hXc : IsClosed X) (hXne : X.Nonempty) (hLip : IsPseudoLipschitz L X) (hL : L < 1) :
    LocallyLipschitz (pseudoDistSq X) :=
  VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mpr
    (isLocallyLipschitzAt_pseudoDistSq hXc hXne hLip hL)

/-- Key derivative identification at differentiable points: if `pseudoDistSq X` is Fréchet
differentiable at $z$ and $y \in m(z)$, then
$D\rho(z) = 2 \langle\langle z - y, \cdot \rangle\rangle$. -/
theorem fderiv_pseudoDistSq_of_differentiableAt {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hLip : IsPseudoLipschitz L X) (hL : L < 1)
    {z y : PseudoEuclid l p} (hdiff : DifferentiableAt ℝ (pseudoDistSq X) z)
    (hy : y ∈ closestPoints X z) :
    fderiv ℝ (pseudoDistSq X) z = (2 : ℝ) • pseudoInnerCLM l p (z - y) := by
  let g : PseudoEuclid l p → ℝ := fun w ↦ pseudoQuad l p (w - y) - pseudoDistSq X w
  have hg_min : IsLocalMin g z := Filter.Eventually.of_forall fun w ↦ by
    change pseudoQuad l p (z - y) - pseudoDistSq X z ≤ pseudoQuad l p (w - y) - pseudoDistSq X w
    have heq : pseudoDistSq X z = pseudoQuad l p (z - y) := by
      rw [pseudoDistSq_eq_pseudoQuad_of_mem_closestPoints hy, pseudoQuad_sub_comm]
    have hle : pseudoDistSq X w ≤ pseudoQuad l p (w - y) := by
      rw [pseudoQuad_sub_comm]
      exact pseudoDistSq_le_of_mem (closestPoints_subset X z hy)
        (bddBelow_pseudoQuad_image hLip hL w)
    linarith
  have hquad_deriv : HasFDerivAt (fun w ↦ pseudoQuad l p (w - y))
      ((2 : ℝ) • pseudoInnerCLM l p (z - y)) z := by
    have hsub : HasFDerivAt (fun w : PseudoEuclid l p ↦ w - y)
        (ContinuousLinearMap.id ℝ (PseudoEuclid l p)) z :=
      (hasFDerivAt_id z).sub_const y
    have hcomp := (hasFDerivAt_pseudoQuad l p (z - y)).comp z hsub
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  have hg_deriv : HasFDerivAt g
      ((2 : ℝ) • pseudoInnerCLM l p (z - y) - fderiv ℝ (pseudoDistSq X) z) z :=
    hquad_deriv.sub hdiff.hasFDerivAt
  have hzero : (2 : ℝ) • pseudoInnerCLM l p (z - y) - fderiv ℝ (pseudoDistSq X) z = 0 := by
    let D : PseudoEuclid l p →L[ℝ] ℝ :=
      (2 : ℝ) • pseudoInnerCLM l p (z - y) - fderiv ℝ (pseudoDistSq X) z
    have hgat := VariationalAnalysis.hasGateauxDerivAt_of_hasFDerivAt hg_deriv
    have hnonneg : ∀ v : PseudoEuclid l p, 0 ≤ D v := fun v ↦ by
      have hline : Tendsto (fun t : ℝ ↦ z + t • v) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
        have hc : Continuous (fun t : ℝ ↦ z + t • v) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hlim : Tendsto (fun t : ℝ ↦ z + t • v) (𝓝 (0 : ℝ)) (𝓝 z) := by
          simpa using hc.tendsto (0 : ℝ)
        exact hlim.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ • (g (z + t • v) - g z) := by
        filter_upwards [hline.eventually hg_min, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with
          t hgt ht0
        exact smul_nonneg (inv_nonneg.mpr ht0.le) (sub_nonneg.mpr hgt)
      exact ge_of_tendsto (hgat v) hev
    ext v
    have h1 := hnonneg v
    have h2 := hnonneg (-v)
    rw [map_neg] at h2
    change D v = 0
    linarith
  exact (sub_eq_zero.mp hzero).symm

private lemma bouligandJacobian_pseudoDistSq_subset {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hXne : X.Nonempty)
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) (x : PseudoEuclid l p) :
    VariationalAnalysis.bouligandJacobian (pseudoDistSq X) x ⊆
      (fun y ↦ (2 : ℝ) • pseudoInnerCLM l p (x - y)) '' closestPoints X x := by
  rintro M hM
  rw [VariationalAnalysis.mem_bouligandJacobian_iff] at hM
  obtain ⟨u, hu, hud, huf⟩ := hM
  choose v hv using fun k ↦ nonempty_closestPoints_of_isPseudoLipschitz hXc hXne hLip hL (u k)
  obtain ⟨U, hU, R, hR⟩ := exists_nhds_ball_closestPoints hXne hLip hL x
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually hU)
  obtain ⟨y, _, φ, hφ_mono, hy_lim⟩ :=
      (isCompact_closedBall (0 : PseudoEuclid l p) R).tendsto_subseq fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR (u (k + N)) (hN (k + N) (Nat.le_add_left N k)) (v (k + N)) (hv (k + N))
  let u' : ℕ → PseudoEuclid l p := fun k ↦ u (φ k + N)
  have hu'_lim : Tendsto u' atTop (𝓝 x) :=
    hu.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
  have hy_mem : y ∈ closestPoints X x :=
    mem_closestPoints_of_tendsto hXc hu'_lim (fun k ↦ hv (φ k + N)) hy_lim
  have hf_lim : Tendsto (fun k ↦ fderiv ℝ (pseudoDistSq X) (u' k)) atTop
      (𝓝 ((2 : ℝ) • pseudoInnerCLM l p (x - y))) := by
    have hcont : Continuous (fun z : PseudoEuclid l p ↦ (2 : ℝ) • pseudoInnerCLM l p z) :=
      (continuous_const : Continuous (fun _ : PseudoEuclid l p ↦ (2 : ℝ))).smul
        (pseudoInnerCLM l p).continuous
    have hlim := (hcont.tendsto (x - y)).comp (hu'_lim.sub hy_lim)
    refine hlim.congr fun k ↦ ?_
    exact (fderiv_pseudoDistSq_of_differentiableAt hLip hL (hud (φ k + N)) (hv (φ k + N))).symm
  have huf' : Tendsto (fun k ↦ fderiv ℝ (pseudoDistSq X) (u' k)) atTop (𝓝 M) :=
    huf.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
  exact ⟨y, hy_mem, tendsto_nhds_unique hf_lim huf'⟩

/-- Theorem 3.8 (Fréchet differentiability off the medial axis): for $x \notin M_X$,
`pseudoDistSq X` has Fréchet derivative $2\langle\langle x - m(x), \cdot\rangle\rangle$ at $x$. -/
theorem hasFDerivAt_pseudoDistSq_of_notMem_medialAxis {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hXne : X.Nonempty)
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) {x : PseudoEuclid l p}
    (hx : x ∉ medialAxis X) :
    HasFDerivAt (pseudoDistSq X) ((2 : ℝ) • pseudoInnerCLM l p (x - closestPoint X x)) x := by
  have hlip_x : VariationalAnalysis.IsLocallyLipschitzAt (pseudoDistSq X) x :=
    isLocallyLipschitzAt_pseudoDistSq hXc hXne hLip hL x
  obtain ⟨K, r, hr, hlipOn⟩ := exists_lipschitzOnWith_pseudoDistSq_ball hXc hXne hLip hL x
  have hB_ne : (VariationalAnalysis.bouligandJacobian (pseudoDistSq X) x).Nonempty :=
    VariationalAnalysis.nonempty_bouligandJacobian (Metric.ball_mem_nhds x hr) hlipOn
  have hsing_m : closestPoints X x = {closestPoint X x} :=
    closestPoints_eq_singleton_closestPoint hx
      (nonempty_closestPoints_of_isPseudoLipschitz hXc hXne hLip hL x)
  have hB_sub : VariationalAnalysis.bouligandJacobian (pseudoDistSq X) x ⊆
      {(2 : ℝ) • pseudoInnerCLM l p (x - closestPoint X x)} := by
    simpa [hsing_m] using bouligandJacobian_pseudoDistSq_subset hXc hXne hLip hL x
  have hB_eq : VariationalAnalysis.bouligandJacobian (pseudoDistSq X) x =
      {(2 : ℝ) • pseudoInnerCLM l p (x - closestPoint X x)} :=
    hB_ne.subset_singleton_iff.mp hB_sub
  have hC_eq : VariationalAnalysis.clarkeSubdiff (pseudoDistSq X) x =
      {(2 : ℝ) • pseudoInnerCLM l p (x - closestPoint X x)} := by
    rw [← VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff hlip_x,
      VariationalAnalysis.clarkeJacobian_def, hB_eq, convexHull_singleton]
  have hstrong := hlip_x.clarkeSubdiff_eq_singleton_iff_hasStrongDerivAt.mp hC_eq
  exact (hlip_x.hasHadamardDerivAt_of_hasStrongDerivAt hstrong).hasFDerivAt_of_finiteDimensional

/-- Theorem 3.8 (gradient form): for $x \notin M_X$, `pseudoDistSq X` has Hilbert gradient
$2 A (x - m(x))$ at $x$. -/
theorem hasGradientAt_pseudoDistSq_of_notMem_medialAxis {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hXne : X.Nonempty)
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) {x : PseudoEuclid l p}
    (hx : x ∉ medialAxis X) :
    HasGradientAt (pseudoDistSq X) ((2 : ℝ) • sigOp l p (x - closestPoint X x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL, ← two_smul_pseudoInnerCLM_eq_innerSL]
  exact hasFDerivAt_pseudoDistSq_of_notMem_medialAxis hXc hXne hLip hL hx

/-- Theorem 3.8 (pointwise gradient identity): for $x \notin M_X$,
$\nabla \rho(x) = 2 A (x - m(x))$. -/
theorem gradient_pseudoDistSq_of_notMem_medialAxis {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hXne : X.Nonempty)
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) {x : PseudoEuclid l p}
    (hx : x ∉ medialAxis X) :
    gradient (pseudoDistSq X) x = (2 : ℝ) • sigOp l p (x - closestPoint X x) :=
  (hasGradientAt_pseudoDistSq_of_notMem_medialAxis hXc hXne hLip hL hx).gradient

/-- Theorem 3.8 ($C^1$ smoothness): `pseudoDistSq X` is $C^1$ on $(\overline{M_X})^c$. -/
theorem contDiffOn_pseudoDistSq_compl_closure_medialAxis {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hXne : X.Nonempty)
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) :
    ContDiffOn ℝ 1 (pseudoDistSq X) (closure (medialAxis X))ᶜ := by
  let U : Set (PseudoEuclid l p) := (closure (medialAxis X))ᶜ
  have hUo : IsOpen U := isClosed_closure.isOpen_compl
  let f' : PseudoEuclid l p → PseudoEuclid l p →L[ℝ] ℝ :=
    fun z ↦ (2 : ℝ) • pseudoInnerCLM l p (z - closestPoint X z)
  intro x hx
  have hf'_cont : ContinuousOn f' U := fun z hz ↦ by
    have hz_notMem : z ∉ medialAxis X := fun hzM ↦ hz (subset_closure hzM)
    have hcp : ContinuousAt (closestPoint X) z :=
      continuousAt_closestPoint_of_notMem_medialAxis hXc hXne hLip hL hz_notMem
    have hcont_at : ContinuousAt f' z :=
      (continuousAt_const : ContinuousAt (fun _ ↦ (2 : ℝ)) z).smul
        ((pseudoInnerCLM l p).continuous.continuousAt.comp (continuousAt_id.sub hcp))
    exact hcont_at.continuousWithinAt
  have hderiv : ∀ y ∈ U, HasFDerivAt (pseudoDistSq X) (f' y) y := fun y hy ↦
    hasFDerivAt_pseudoDistSq_of_notMem_medialAxis hXc hXne hLip hL
      (fun hyM ↦ hy (subset_closure hyM))
  exact (contDiffAt_one_iff.mpr ⟨f', U, hUo.mem_nhds hx, hf'_cont, hderiv⟩).contDiffWithinAt

end GradientPseudoDistSq

/-! ### Corollary 3.9: Closest-Point Recovery from the Gradient (`L241-246`) -/

section ClosestPointRecovery

/-- Corollary 3.9 (`main.tex:241-246`): for $x \notin M_X$,
`closestPoint X x = x - (1 / 2 : ℝ) • sigOp l p (gradient (pseudoDistSq X) x)`. -/
theorem closestPoint_eq_sub_half_sigOp_gradient {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hXne : X.Nonempty)
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) {x : PseudoEuclid l p}
    (hx : x ∉ medialAxis X) :
    closestPoint X x = x - (1 / 2 : ℝ) • sigOp l p (gradient (pseudoDistSq X) x) := by
  rw [gradient_pseudoDistSq_of_notMem_medialAxis hXc hXne hLip hL hx, map_smul, sigOp_sigOp,
    smul_smul]
  norm_num

/-- Corollary 3.9 (singleton multifunction form): for $x \notin M_X$,
$m(x) = \{x - \frac{1}{2} A \nabla \rho(x)\}$. -/
theorem closestPoints_eq_singleton_sub_half_sigOp_gradient {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hXne : X.Nonempty)
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) {x : PseudoEuclid l p}
    (hx : x ∉ medialAxis X) :
    closestPoints X x = {x - (1 / 2 : ℝ) • sigOp l p (gradient (pseudoDistSq X) x)} := by
  rw [closestPoints_eq_singleton_closestPoint hx
      (nonempty_closestPoints_of_isPseudoLipschitz hXc hXne hLip hL x),
    closestPoint_eq_sub_half_sigOp_gradient hXc hXne hLip hL hx]

end ClosestPointRecovery

/-! ### Theorem 3.10: Clarke Subdifferential, Medial Axis, Zeroes, and Continuity (`L248-256`) -/

section ClarkeAndCharacterizations

/-- Theorem 3.10(1) (dual-space Clarke generalized gradient):
$\partial \rho(x) =
  \mathrm{cnv}\{2\langle\langle x - y, \cdot\rangle\rangle \mid y \in m(x)\}$. -/
theorem clarkeSubdiff_pseudoDistSq_eq {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)}
    (hXc : IsClosed X) (hXne : X.Nonempty) (hLip : IsPseudoLipschitz L X) (hL : L < 1)
    (x : PseudoEuclid l p) :
    VariationalAnalysis.clarkeSubdiff (pseudoDistSq X) x =
      convexHull ℝ ((fun y ↦ (2 : ℝ) • pseudoInnerCLM l p (x - y)) '' closestPoints X x) := by
  have hlip_x : VariationalAnalysis.IsLocallyLipschitzAt (pseudoDistSq X) x :=
    isLocallyLipschitzAt_pseudoDistSq hXc hXne hLip hL x
  refine Subset.antisymm ?_ ?_
  · rw [← VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff hlip_x,
      VariationalAnalysis.clarkeJacobian_def]
    exact convexHull_mono (bouligandJacobian_pseudoDistSq_subset hXc hXne hLip hL x)
  · refine convexHull_min ?_ (VariationalAnalysis.convex_clarkeSubdiff (pseudoDistSq X) x)
    rintro _ ⟨y, hy, rfl⟩
    let t : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
    let xk : ℕ → PseudoEuclid l p := fun k ↦ (1 - t k) • y + t k • x
    have ht_Ico : ∀ k : ℕ, t k ∈ Set.Ico (0 : ℝ) 1 := fun k ↦
      ⟨sub_nonneg.mpr (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
          (by positivity)), sub_lt_self 1 (one_div_pos.mpr (by positivity))⟩
    have hx_strict : ∀ k : ℕ, xk k ∈ strictNormalSet X y := fun k ↦
      Ico_segment_subset_strictNormalSet (hLip.isAcausal hL) (closestPoints_subset X x hy)
        (mem_normalSet_iff.mpr hy) (ht_Ico k)
    have hxk_not_medial : ∀ k : ℕ, xk k ∉ medialAxis X := fun k hkM ↦ by
      rw [mem_medialAxis_iff] at hkM
      obtain ⟨a, ha, b, hb, hab⟩ := hkM
      have hsing := mem_strictNormalSet_iff.mp (hx_strict k)
      rw [hsing, mem_singleton_iff] at ha hb
      exact hab (ha.trans hb.symm)
    have hxk_cp : ∀ k : ℕ, closestPoint X (xk k) = y := fun k ↦ by
      have hmem : closestPoint X (xk k) ∈ closestPoints X (xk k) :=
        closestPoint_mem (nonempty_closestPoints_of_isPseudoLipschitz hXc hXne hLip hL (xk k))
      rwa [mem_strictNormalSet_iff.mp (hx_strict k), mem_singleton_iff] at hmem
    have ht_lim : Tendsto t atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1) |>.congr fun k ↦ by dsimp; push_cast; ring)
    have hxk_lim : Tendsto xk atTop (𝓝 x) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim).smul
        (tendsto_const_nhds (x := y))).add (ht_lim.smul (tendsto_const_nhds (x := x)))
    have hξ_mem : ∀ k : ℕ,
        (2 : ℝ) • pseudoInnerCLM l p (xk k - y) ∈
          VariationalAnalysis.clarkeSubdiff (pseudoDistSq X) (xk k) := fun k ↦ by
      have hf := hasFDerivAt_pseudoDistSq_of_notMem_medialAxis hXc hXne hLip hL (hxk_not_medial k)
      rw [hxk_cp k] at hf
      exact (VariationalAnalysis.hasGateauxDerivAt_of_hasFDerivAt hf).mem_clarkeSubdiff
    have hξ_lim : Tendsto (fun k ↦ (2 : ℝ) • pseudoInnerCLM l p (xk k - y)) atTop
        (𝓝 ((2 : ℝ) • pseudoInnerCLM l p (x - y))) :=
      ((tendsto_const_nhds (x := (2 : ℝ))).smul
        ((pseudoInnerCLM l p).continuous.tendsto (x - y))).comp
        (hxk_lim.sub tendsto_const_nhds)
    exact VariationalAnalysis.mem_clarkeSubdiff_of_tendsto hlip_x hxk_lim hξ_mem hξ_lim

/-- Theorem 3.10(1) (image of convex hull, dual-space form):
$\partial \rho(x) =
  \{2\langle\langle x - y, \cdot\rangle\rangle \mid y \in \mathrm{cnv}\, m(x)\}$. -/
theorem clarkeSubdiff_pseudoDistSq_eq_image_convexHull {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hXne : X.Nonempty)
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) (x : PseudoEuclid l p) :
    VariationalAnalysis.clarkeSubdiff (pseudoDistSq X) x =
      (fun y ↦ (2 : ℝ) • pseudoInnerCLM l p (x - y)) '' convexHull ℝ (closestPoints X x) := by
  let A : PseudoEuclid l p →ᵃ[ℝ] (PseudoEuclid l p →L[ℝ] ℝ) :=
    { toFun := fun y ↦ (2 : ℝ) • pseudoInnerCLM l p (x - y)
      linear := -((2 : ℝ) • (pseudoInnerCLM l p).toLinearMap)
      map_vadd' := fun a b ↦ by
        simp only [vadd_eq_add, LinearMap.neg_apply, LinearMap.smul_apply,
          ContinuousLinearMap.coe_coe, map_sub, map_add, smul_sub, smul_add]
        abel }
  rw [clarkeSubdiff_pseudoDistSq_eq hXc hXne hLip hL x]
  exact (A.image_convexHull (closestPoints X x)).symm

/-- Theorem 3.10(1) (Hilbert-space gradient Clarke subdifferential):
$\partial_C^H \rho(x) = \mathrm{cnv}\{2 A (x - y) \mid y \in m(x)\}$. -/
theorem clarkeGradSubdiff_pseudoDistSq_eq {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)}
    (hXc : IsClosed X) (hXne : X.Nonempty) (hLip : IsPseudoLipschitz L X) (hL : L < 1)
    (x : PseudoEuclid l p) :
    VariationalAnalysis.clarkeGradSubdiff (pseudoDistSq X) x =
      convexHull ℝ ((fun y ↦ (2 : ℝ) • sigOp l p (x - y)) '' closestPoints X x) := by
  let φ : PseudoEuclid l p →ₗ[ℝ] (PseudoEuclid l p →L[ℝ] ℝ) := (innerSL ℝ).toLinearMap
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    have h1 := DFunLike.congr_fun hab (a - b)
    simp only [φ, ContinuousLinearMap.coe_coe, innerSL_apply_apply] at h1
    have h0 : ⟪a - b, a - b⟫_ℝ = 0 := by rw [inner_sub_left, h1, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  ext g
  rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff,
    clarkeSubdiff_pseudoDistSq_eq hXc hXne hLip hL x]
  have himg : (fun y ↦ (2 : ℝ) • pseudoInnerCLM l p (x - y)) '' closestPoints X x =
      φ '' ((fun y ↦ (2 : ℝ) • sigOp l p (x - y)) '' closestPoints X x) := by
    rw [← image_comp]
    refine image_congr fun y _ ↦ ?_
    exact two_smul_pseudoInnerCLM_eq_innerSL (x - y)
  rw [himg, ← φ.image_convexHull]
  change φ g ∈ φ '' _ ↔ _
  exact hφ_inj.mem_set_image

/-- Theorem 3.10(1) (image of convex hull, Hilbert-space form):
$\partial_C^H \rho(x) = \{2 A (x - y) \mid y \in \mathrm{cnv}\, m(x)\}$. -/
theorem clarkeGradSubdiff_pseudoDistSq_eq_image_convexHull {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hXne : X.Nonempty)
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) (x : PseudoEuclid l p) :
    VariationalAnalysis.clarkeGradSubdiff (pseudoDistSq X) x =
      (fun y ↦ (2 : ℝ) • sigOp l p (x - y)) '' convexHull ℝ (closestPoints X x) := by
  let A : PseudoEuclid l p →ᵃ[ℝ] PseudoEuclid l p :=
    { toFun := fun y ↦ (2 : ℝ) • sigOp l p (x - y)
      linear := -((2 : ℝ) • (sigOp l p).toLinearMap)
      map_vadd' := fun a b ↦ by
        change (2 : ℝ) • sigOp l p (x - (b + a)) =
          -((2 : ℝ) • sigOp l p b) + (2 : ℝ) • sigOp l p (x - a)
        rw [add_comm b a, sub_add_eq_sub_sub, map_sub, smul_sub]
        abel }
  rw [clarkeGradSubdiff_pseudoDistSq_eq hXc hXne hLip hL x]
  exact (A.image_convexHull (closestPoints X x)).symm

/-- Theorem 3.10(2a): $x \in M_X \iff \partial \rho(x)$ is nontrivial. -/
theorem mem_medialAxis_iff_nontrivial_clarkeSubdiff {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hXne : X.Nonempty)
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) (x : PseudoEuclid l p) :
    x ∈ medialAxis X ↔ (VariationalAnalysis.clarkeSubdiff (pseudoDistSq X) x).Nontrivial := by
  refine ⟨fun hx ↦ ?_, fun hnt ↦ by_contra fun hx ↦ ?_⟩
  · obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := mem_medialAxis_iff.mp hx
    rw [clarkeSubdiff_pseudoDistSq_eq hXc hXne hLip hL x]
    refine ⟨(2 : ℝ) • pseudoInnerCLM l p (x - y₁),
      subset_convexHull ℝ _ ⟨y₁, hy₁, rfl⟩,
      (2 : ℝ) • pseudoInnerCLM l p (x - y₂),
      subset_convexHull ℝ _ ⟨y₂, hy₂, rfl⟩, ?_⟩
    exact fun heq ↦ hne (injective_two_smul_pseudoInnerCLM_sub x heq)
  · rw [clarkeSubdiff_pseudoDistSq_eq hXc hXne hLip hL x,
      closestPoints_eq_singleton_closestPoint hx
        (nonempty_closestPoints_of_isPseudoLipschitz hXc hXne hLip hL x),
      Set.image_singleton, convexHull_singleton] at hnt
    exact not_nontrivial_singleton hnt

/-- Theorem 3.10(2b): $x \in M_X \iff \#\partial \rho(x) \neq 1$. -/
theorem mem_medialAxis_iff_ncard_clarkeSubdiff_ne_one {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hXne : X.Nonempty)
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) (x : PseudoEuclid l p) :
    x ∈ medialAxis X ↔ (VariationalAnalysis.clarkeSubdiff (pseudoDistSq X) x).ncard ≠ 1 := by
  rw [mem_medialAxis_iff_nontrivial_clarkeSubdiff hXc hXne hLip hL x]
  refine ⟨fun hnt hcard ↦ ?_, fun hne ↦ ?_⟩
  · obtain ⟨ξ, hξ⟩ := Set.ncard_eq_one.mp hcard
    rw [hξ] at hnt
    exact not_nontrivial_singleton hnt
  · obtain ⟨ξ, hξ⟩ :=
      (isLocallyLipschitzAt_pseudoDistSq hXc hXne hLip hL x).nonempty_clarkeSubdiff
    by_contra hnot
    have hsub : (VariationalAnalysis.clarkeSubdiff (pseudoDistSq X) x).Subsingleton :=
      Set.not_nontrivial_iff.mp hnot
    have hsing : VariationalAnalysis.clarkeSubdiff (pseudoDistSq X) x = {ξ} :=
      hsub.eq_singleton_of_mem hξ
    exact hne (by rw [hsing, Set.ncard_singleton])

/-- Theorem 3.10(2c): $x \in M_X \iff \rho(\cdot, X)$ is not differentiable at $x$. -/
theorem mem_medialAxis_iff_not_differentiableAt {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hXne : X.Nonempty)
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) (x : PseudoEuclid l p) :
    x ∈ medialAxis X ↔ ¬ DifferentiableAt ℝ (pseudoDistSq X) x := by
  refine ⟨fun hx hdiff ↦ ?_, fun hnot ↦ by_contra fun hx ↦ ?_⟩
  · obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := mem_medialAxis_iff.mp hx
    have h1 := fderiv_pseudoDistSq_of_differentiableAt hLip hL hdiff hy₁
    have h2 := fderiv_pseudoDistSq_of_differentiableAt hLip hL hdiff hy₂
    exact hne (injective_two_smul_pseudoInnerCLM_sub x (h1.symm.trans h2))
  · exact hnot
      (hasFDerivAt_pseudoDistSq_of_notMem_medialAxis hXc hXne hLip hL hx).differentiableAt

/-- Theorem 3.10(3) (outside $M_X$): for $x \notin M_X$, $\nabla \rho(x) = 0 \iff x \in X$. -/
theorem gradient_pseudoDistSq_eq_zero_iff {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hXne : X.Nonempty)
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) {x : PseudoEuclid l p}
    (hx : x ∉ medialAxis X) :
    gradient (pseudoDistSq X) x = 0 ↔ x ∈ X := by
  rw [gradient_pseudoDistSq_of_notMem_medialAxis hXc hXne hLip hL hx]
  refine ⟨fun h0 ↦ ?_, fun hxX ↦ ?_⟩
  · have hsig : sigOp l p (x - closestPoint X x) = 0 :=
      smul_eq_zero.mp h0 |>.resolve_left (by norm_num)
    have hsub : x - closestPoint X x = 0 :=
      (sigOp l p).injective (by simpa using hsig)
    rw [sub_eq_zero.mp hsub]
    exact closestPoints_subset X x
      (closestPoint_mem (nonempty_closestPoints_of_isPseudoLipschitz hXc hXne hLip hL x))
  · have hsing := closestPoints_eq_singleton_of_mem (hLip.isAcausal hL) hxX
    have hmem : closestPoint X x ∈ closestPoints X x :=
      closestPoint_mem (nonempty_closestPoints_of_isPseudoLipschitz hXc hXne hLip hL x)
    rw [hsing, mem_singleton_iff] at hmem
    rw [hmem, sub_self, map_zero, smul_zero]

/-- Theorem 3.10(3) (global form guarding totalized `gradient`):
`DifferentiableAt ℝ (pseudoDistSq X) x ∧ gradient (pseudoDistSq X) x = 0 ↔ x ∈ X`. -/
theorem differentiableAt_and_gradient_pseudoDistSq_eq_zero_iff {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hXne : X.Nonempty)
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) (x : PseudoEuclid l p) :
    (DifferentiableAt ℝ (pseudoDistSq X) x ∧ gradient (pseudoDistSq X) x = 0) ↔ x ∈ X := by
  refine ⟨fun ⟨hdiff, hgrad⟩ ↦ ?_, fun hxX ↦ ?_⟩
  · have hx : x ∉ medialAxis X :=
      (mem_medialAxis_iff_not_differentiableAt hXc hXne hLip hL x).not.mpr (not_not.mpr hdiff)
    exact (gradient_pseudoDistSq_eq_zero_iff hXc hXne hLip hL hx).mp hgrad
  · have hx : x ∉ medialAxis X :=
      Set.disjoint_right.mp (disjoint_medialAxis_of_isAcausal (hLip.isAcausal hL)) hxX
    exact ⟨(hasFDerivAt_pseudoDistSq_of_notMem_medialAxis hXc hXne hLip hL hx).differentiableAt,
      (gradient_pseudoDistSq_eq_zero_iff hXc hXne hLip hL hx).mpr hxX⟩

/-- Theorem 3.10(4): $\nabla \rho$ is continuous on $(\mathbb{R}_{(l,p)} \setminus M_X)$. -/
theorem continuousOn_gradient_pseudoDistSq {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hXne : X.Nonempty)
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) :
    ContinuousOn (gradient (pseudoDistSq X)) (medialAxis X)ᶜ := by
  intro x hx
  have hcp : ContinuousAt (closestPoint X) x :=
    continuousAt_closestPoint_of_notMem_medialAxis hXc hXne hLip hL hx
  have hcont : ContinuousAt (fun z ↦ (2 : ℝ) • sigOp l p (z - closestPoint X z)) x :=
    (continuousAt_const : ContinuousAt (fun _ ↦ (2 : ℝ)) x).smul
      ((sigOp l p).continuous.continuousAt.comp (continuousAt_id.sub hcp))
  refine hcont.continuousWithinAt.congr ?_ ?_
  · intro z hz
    exact gradient_pseudoDistSq_of_notMem_medialAxis hXc hXne hLip hL hz
  · exact gradient_pseudoDistSq_of_notMem_medialAxis hXc hXne hLip hL hx

end ClarkeAndCharacterizations

/-! ### Question 3.11: Half-Space Obstruction for Nonempty Medial Axis (`L258-260`) -/

section HalfspaceQuestion

/-- Question 3.11 (`main.tex:258-260`): is $M_X \neq \emptyset$ whenever $X$ is nonempty, closed,
$L$-pseudo-Lipschitz ($L < 1$), definable in `D`, and $\pi_l(X)$ contains no half-space of
$\mathbb{R}^l$? -/
def halfspaceMedialAxisNonemptyQuestion (l p : ℕ) (D : Real.OMinimalStructure) : Prop :=
  ∀ (L : ℝ) (X : Set (PseudoEuclid l p)),
    IsClosed X → X.Nonempty → IsPseudoLipschitz L X → L < 1 → IsDefinableSet D X →
    (¬ ∃ (v : EuclideanSpace ℝ (Fin l)) (c : ℝ),
      v ≠ 0 ∧ {u | c ≤ ⟪v, u⟫_ℝ} ⊆ projLeft l p '' X) →
    (medialAxis X).Nonempty

lemma halfspaceMedialAxisNonemptyQuestion_def (l p : ℕ) (D : Real.OMinimalStructure) :
    halfspaceMedialAxisNonemptyQuestion l p D =
      (∀ (L : ℝ) (X : Set (PseudoEuclid l p)),
        IsClosed X → X.Nonempty → IsPseudoLipschitz L X → L < 1 → IsDefinableSet D X →
        (¬ ∃ (v : EuclideanSpace ℝ (Fin l)) (c : ℝ),
          v ≠ 0 ∧ {u | c ≤ ⟪v, u⟫_ℝ} ⊆ projLeft l p '' X) →
        (medialAxis X).Nonempty) := by rfl

@[simp] lemma halfspaceMedialAxisNonemptyQuestion_iff {l p : ℕ} {D : Real.OMinimalStructure} :
    halfspaceMedialAxisNonemptyQuestion l p D ↔
      ∀ (L : ℝ) (X : Set (PseudoEuclid l p)),
        IsClosed X → X.Nonempty → IsPseudoLipschitz L X → L < 1 → IsDefinableSet D X →
        (¬ ∃ (v : EuclideanSpace ℝ (Fin l)) (c : ℝ),
          v ≠ 0 ∧ {u | c ≤ ⟪v, u⟫_ℝ} ⊆ projLeft l p '' X) →
        (medialAxis X).Nonempty := by exact Iff.rfl

end HalfspaceQuestion

/-! ### Repaired Lemma 3.12: Local Piece Decomposition of `pseudoDistSq` (`L262-265`) -/

section LocalPieces

/-- Repaired Lemma 3.12 (`main.tex:262-265`): if $X$ is closed, nonempty, and
$L$-pseudo-Lipschitz with $L < 1$, and $B(x_0, r) \cap X = \bigcup_{j=1}^k X_j$ ($k \ge 1$) with
each $X_j$ nonempty (not even needing pairwise disjointness), then
$\rho(x, X) = \min_{j=1}^k \rho(x, X_j)$ on a neighborhood of $x_0$. -/
theorem pseudoDistSq_eq_inf_pieces_near {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)}
    (hXc : IsClosed X) (hXne : X.Nonempty) (hLip : IsPseudoLipschitz L X) (hL : L < 1)
    {x₀ : PseudoEuclid l p} {r : ℝ} {k : ℕ} (hk : 1 ≤ k)
    {X_piece : Fin k → Set (PseudoEuclid l p)}
    (hunion : pseudoBall x₀ r ∩ X = ⋃ j : Fin k, X_piece j)
    (hpiece_ne : ∀ j, (X_piece j).Nonempty) :
    ∃ U ∈ 𝓝 x₀, ∀ x ∈ U,
      pseudoDistSq X x = ⨅ j : Fin k, pseudoDistSq (X_piece j) x := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hpiece_sub : ∀ j : Fin k, X_piece j ⊆ X := fun j z hz ↦ by
    have hz' : z ∈ pseudoBall x₀ r ∩ X := hunion ▸ mem_iUnion.mpr ⟨j, hz⟩
    exact hz'.2
  have hpiece_lip : ∀ j : Fin k, IsPseudoLipschitz L (X_piece j) := fun j ↦
    isPseudoLipschitz_mono_subset (hpiece_sub j) hLip
  have hcp_sub : closestPoints X x₀ ⊆ pseudoBall x₀ r := fun y hy ↦ by
    obtain ⟨z₀, hz₀⟩ := hpiece_ne ⟨0, hk⟩
    have hz₀' : z₀ ∈ pseudoBall x₀ r ∩ X := hunion ▸ mem_iUnion.mpr ⟨⟨0, hk⟩, hz₀⟩
    have hle := (mem_closestPoints_iff.mp hy).2 z₀ hz₀'.2
    rw [pseudoQuad_sub_comm l p y x₀, pseudoQuad_sub_comm l p z₀ x₀] at hle
    exact mem_pseudoBall_iff.mpr (hle.trans_lt (mem_pseudoBall_iff.mp hz₀'.1))
  obtain ⟨U, hU, hU_sub⟩ := eventually_closestPoints_subset_of_isOpen hXc hXne hLip hL
    (isOpen_pseudoBall x₀ r) hcp_sub |>.exists_mem
  refine ⟨U, hU, fun x hxU ↦ ?_⟩
  obtain ⟨y, hy⟩ := nonempty_closestPoints_of_isPseudoLipschitz hXc hXne hLip hL x
  have hy_ball : y ∈ pseudoBall x₀ r ∩ X := ⟨hU_sub x hxU hy, closestPoints_subset X x hy⟩
  rw [hunion, mem_iUnion] at hy_ball
  obtain ⟨j₀, hj₀⟩ := hy_ball
  have hle_j : ∀ j : Fin k, pseudoDistSq X x ≤ pseudoDistSq (X_piece j) x := fun j ↦ by
    obtain ⟨z, hz⟩ := hpiece_ne j
    rw [pseudoDistSq_eq_sInf (hpiece_ne j) (bddBelow_pseudoQuad_image (hpiece_lip j) hL x)]
    refine le_csInf ⟨pseudoQuad l p (z - x), z, hz, rfl⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [pseudoDistSq_eq_pseudoQuad_of_mem_closestPoints hy]
    exact (mem_closestPoints_iff.mp hy).2 q (hpiece_sub j hq)
  have hge_j₀ : pseudoDistSq (X_piece j₀) x ≤ pseudoDistSq X x := by
    rw [pseudoDistSq_eq_pseudoQuad_of_mem_closestPoints hy]
    exact pseudoDistSq_le_of_mem hj₀ (bddBelow_pseudoQuad_image (hpiece_lip j₀) hL x)
  exact le_antisymm (le_ciInf hle_j)
    ((ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) j₀).trans hge_j₀)

end LocalPieces

end Papers.arxiv_2502_06746
