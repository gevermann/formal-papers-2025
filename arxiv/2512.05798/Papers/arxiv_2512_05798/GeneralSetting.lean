module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanha Behera, Junming Liu, P. Muthukumar,
   "Multiplicative operators on analytic function spaces", arXiv:2512.05798 (v1),
   https://arxiv.org/abs/2512.05798v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra
public import Papers.arxiv_2512_05798.Basic
public import Papers.arxiv_2512_05798.ClassicalSpaces
public import Papers.arxiv_2512_05798.HardyAndDiskAlgebra

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Dual Evaluation Criterion, Even $H^\infty$ Counterexample, and Multiplier Subspaces

This module formalizes Section 6 (`\label{multopcompsec}`, lines 725–926) of Behera, Liu, and
Muthukumar (`arXiv:2512.05798v1`) under standard Lean axioms:

1. **Dual evaluation-preservation criterion**:
   `isCompositionOp_iff_dual_maps_eval_outside_countable` proves that on any normed space
   $\mathcal{A}$ of analytic functions on $\mathbb{D} = B(0, 1)$ with continuous point evaluations
   $K_z$ ($z \in \mathbb{D}$) and a **nonzero** element $g \in \mathcal{A}$ together with an
   analytic univalent map $\psi$ on $\mathbb{D}$ satisfying $\psi g \in \mathcal{A}$, a bounded
   linear operator $T : \mathcal{A} \to \mathcal{A}$ is a composition operator if and only if
   $T^*$ maps $\{K_x : x \in \mathbb{D} \setminus S\}$ into $\{K_w : w \in \mathbb{D}\}$ for some
   countable set $S \subseteq \mathbb{D}$ having no accumulation points in $\mathbb{D}$.
2. **Even $H^\infty(\mathbb{D})$ counterexample without $g \neq 0$**:
   `EvenHInftySubspace`, `evenShiftOp`, `not_isCompositionOp_evenShiftOp`, and
   `exists_counterexample_aconjugcompop_zero_g` construct the closed Banach subspace of even
   bounded holomorphic functions on $\mathbb{D}$ and the bounded linear operator
   $(T f)(z) = f(((z^2 - 1/4)/2)^{1/2})$ whose adjoint preserves point evaluations at every point
   of $\mathbb{D}$ ($S = \emptyset$) while $T$ is not a composition operator.
3. **Multiplier subspaces $\psi \mathcal{A}$, algebraic consistency, and rigidity**:
   - `MultiplierSubspace`: the normed subspace $\psi \mathcal{A} \subseteq \mathcal{A}$ induced
     by any multiplier $\psi$ mapping $\mathcal{A}$ into itself on $\mathbb{D}$.
   - `isAlgebraicallyConsistent_multiplierSubspace`: algebraic consistency
     transfers from a Banach analytic disc space $\mathcal{A}$ (with dense polynomials and
     polynomial multipliers) to every multiplier subspace $\psi \mathcal{A}$.
   - `isAlmostMultiplicative_iff_isCompositionOp_multiplierSubspace`:
     every nonzero bounded linear operator on $\psi \mathcal{A}$ is almost multiplicative if and
     only if it is a composition operator.
   - `not_separatesPoints_multiplierSubspace_of_two_zeros` and concrete
     specializations to `Complex.DiskHardySpace p` ($H^p$, $1 \le p < \infty$),
     `LittleBlochSpace` ($\mathcal{B}_0$), `AnalyticBesovSpace p` ($B_p$, $1 < p < \infty$), and
     `Complex.DiskWeightedBergmanSpace p α` ($A_\alpha^p$, $1 \le p < \infty$, $\alpha > -1$),
     including the explicit non-separating multiplier $\psi(z) = z^2 - 1/4$.

## Main declarations

* `Papers.arxiv_2512_05798.isCompositionOp_iff_dual_maps_eval_outside_countable`
* `Papers.arxiv_2512_05798.evenHInftySubmodule`,
  `Papers.arxiv_2512_05798.isClosed_evenHInftySubmodule`,
  `Papers.arxiv_2512_05798.EvenHInftySubspace`,
  `Papers.arxiv_2512_05798.evenShiftOp`,
  `Papers.arxiv_2512_05798.not_isCompositionOp_evenShiftOp`,
  `Papers.arxiv_2512_05798.exists_counterexample_aconjugcompop_zero_g`
* `Papers.arxiv_2512_05798.MultiplierSubspace`,
  `Papers.arxiv_2512_05798.isAlgebraicallyConsistent_multiplierSubspace`,
  `Papers.arxiv_2512_05798.isAlmostMultiplicative_iff_isCompositionOp_multiplierSubspace`,
  `Papers.arxiv_2512_05798.not_separatesPoints_multiplierSubspace_of_two_zeros`
* `Papers.arxiv_2512_05798.isAlmostMultiplicative_iff_isCompositionOp_multiplier_hardy`,
  `Papers.arxiv_2512_05798.isAlmostMultiplicative_iff_isCompositionOp_multiplier_littleBloch`,
  `Papers.arxiv_2512_05798.isAlmostMultiplicative_iff_isCompositionOp_multiplier_analyticBesov`,
  `Papers.arxiv_2512_05798.isAlmostMultiplicative_iff_isCompositionOp_multiplier_weightedBergman`,
  `Papers.arxiv_2512_05798.remark_cowen_twoZeroSymbol_hardy`,
  `Papers.arxiv_2512_05798.remark_cowen_twoZeroSymbol_littleBloch`,
  `Papers.arxiv_2512_05798.remark_cowen_twoZeroSymbol_analyticBesov`,
  `Papers.arxiv_2512_05798.remark_cowen_twoZeroSymbol_weightedBergman`

## Source correspondence

In `Multiplicative_operators_5-12-2025.tex`:
* Section 6, Theorem 6.1 (`\label{Aconjugcompop}`, lines 730–775):
  `isCompositionOp_iff_dual_maps_eval_outside_countable`, `EvenHInftySubspace`, `evenShiftOp`,
  `not_isCompositionOp_evenShiftOp`, `exists_counterexample_aconjugcompop_zero_g`.
* Section 6, Proposition 6.7 (`\label{subspalgcons}`, lines 858–894):
  `MultiplierSubspace`, `isAlgebraicallyConsistent_multiplierSubspace`.
* Section 6, Corollary 6.8 (`\label{almultopsubsp}`, lines 896–917):
  `isAlmostMultiplicative_iff_isCompositionOp_multiplierSubspace`,
  `isAlmostMultiplicative_iff_isCompositionOp_multiplier_hardy`,
  `isAlmostMultiplicative_iff_isCompositionOp_multiplier_littleBloch`,
  `isAlmostMultiplicative_iff_isCompositionOp_multiplier_analyticBesov`,
  `isAlmostMultiplicative_iff_isCompositionOp_multiplier_weightedBergman`.
* Section 6, Remark 6.9 (`\label{remonCowen}`, lines 918–925):
  `not_separatesPoints_multiplierSubspace_of_two_zeros`,
  `remark_cowen_twoZeroSymbol_hardy`,
  `remark_cowen_twoZeroSymbol_littleBloch`,
  `remark_cowen_twoZeroSymbol_analyticBesov`,
  `remark_cowen_twoZeroSymbol_weightedBergman`.

## Formalization Notes

In `arXiv:2512.05798v1`, Section 6, Theorem 6.1 (`\label{Aconjugcompop}`, lines 735–736),
condition (ii) is written as "there exists $g \in \mathcal{A}$ and a univalent function $\psi$
analytic on $\mathbb{D}$ such that $\psi g \in \mathcal{A}$", omitting $g \neq 0$. The proof on
lines 763–765 divides $(\psi \circ \varphi)(g \circ \varphi)$ by $g \circ \varphi$, which requires
$g \circ \varphi \not\equiv 0$ (and when $T g = 0$, $g \neq 0$ ensures the zero set of $g$ in
$\mathbb{D}$ is countable). Without $g \neq 0$, taking $g = 0$ makes condition (ii) hold trivially
on every normed space of analytic functions on $\mathbb{D}$; the declaration
`exists_counterexample_aconjugcompop_zero_g` exhibits the closed Banach subspace
`EvenHInftySubspace` of even functions in $H^\infty(\mathbb{D})$ and the bounded operator
`evenShiftOp` satisfying all stated hypotheses with $g = 0$ and $S = \emptyset$ while failing to be
a composition operator. Adding `g ≠ 0` restores the theorem in full generality
(`isCompositionOp_iff_dual_maps_eval_outside_countable`), including both the generic case
$T g \neq 0$ and the degenerate case $T g = 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_05798

open Complex Filter Metric Set Topology

/-! ### Private Helpers on Isolated Sets, Removable Singularities, and Zero Sets -/

section PrivateHelpers

private lemma not_accPt_empty (z : ℂ) : ¬ AccPt z (𝓟 (∅ : Set ℂ)) := fun h ↦ by
  rcases accPt_iff_nhds.mp h univ univ_mem with ⟨_, ⟨_, hy⟩, _⟩
  exact hy

private lemma exists_ball_punctured_disjoint_of_not_accPt {E : Set ℂ} {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hacc : ¬ AccPt z₀ (𝓟 E)) :
    ∃ r > 0, ball z₀ r ⊆ ball (0 : ℂ) 1 ∧ ∀ y ∈ ball z₀ r, y ≠ z₀ → y ∉ E := by
  rw [accPt_iff_nhds] at hacc
  push Not at hacc
  rcases hacc with ⟨V, hV, hVE⟩
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem (isOpen_ball.mem_nhds hz₀) hV) with
    ⟨r, hr, hr_sub⟩
  exact ⟨r, hr, fun y hy ↦ (hr_sub hy).1, fun y hy hne hyE ↦ hne (hVE y ⟨(hr_sub hy).2, hyE⟩)⟩

private lemma not_accPt_union_of_ball {E₁ E₂ : Set ℂ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (h₁ : ¬ AccPt z (𝓟 E₁)) (h₂ : ¬ AccPt z (𝓟 E₂)) : ¬ AccPt z (𝓟 (E₁ ∪ E₂)) := by
  obtain ⟨r₁, hr₁, _, hd₁⟩ := exists_ball_punctured_disjoint_of_not_accPt hz h₁
  obtain ⟨r₂, hr₂, _, hd₂⟩ := exists_ball_punctured_disjoint_of_not_accPt hz h₂
  intro hacc
  obtain ⟨y, ⟨hy_ball, hy_union⟩, hy_ne⟩ :=
    accPt_iff_nhds.mp hacc (ball z (min r₁ r₂)) (ball_mem_nhds z (lt_min hr₁ hr₂))
  exact hy_union.elim
    (hd₁ y (ball_subset_ball (min_le_left r₁ r₂) hy_ball) hy_ne)
    (hd₂ y (ball_subset_ball (min_le_right r₁ r₂) hy_ball) hy_ne)

private lemma isOpen_ball_diff_of_not_accPt {E : Set ℂ}
    (hacc : ∀ z ∈ ball (0 : ℂ) 1, ¬ AccPt z (𝓟 E)) :
    IsOpen (ball (0 : ℂ) 1 \ E) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨hz_ball, hz_notE⟩
  obtain ⟨r, hr, hr_sub, hr_disj⟩ := exists_ball_punctured_disjoint_of_not_accPt hz_ball
    (hacc z hz_ball)
  refine ⟨r, hr, fun y hy ↦ ⟨hr_sub hy, fun hyE ↦ ?_⟩⟩
  rcases eq_or_ne y z with rfl | hne
  · exact hz_notE hyE
  · exact hr_disj y hy hne hyE

private lemma subset_closure_ball_diff_of_not_accPt {E : Set ℂ}
    (hacc : ∀ z ∈ ball (0 : ℂ) 1, ¬ AccPt z (𝓟 E)) :
    ball (0 : ℂ) 1 ⊆ closure (ball (0 : ℂ) 1 \ E) := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr, hr_sub, hr_disj⟩ := exists_ball_punctured_disjoint_of_not_accPt hz (hacc z hz)
  let δ : ℝ := min r ε / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hr hε)
  have hδ_lt_r : δ < r := (half_lt_self (lt_min hr hε)).trans_le (min_le_left r ε)
  have hδ_lt_ε : δ < ε := (half_lt_self (lt_min hr hε)).trans_le (min_le_right r ε)
  let y : ℂ := z + (δ : ℂ)
  have hdist_yz : dist y z = δ := by
    rw [dist_eq_norm, show y - z = (δ : ℂ) by dsimp only [y]; ring,
      Complex.norm_of_nonneg hδ_pos.le]
  have hy_ball_z : y ∈ ball z r := by rw [mem_ball, hdist_yz]; exact hδ_lt_r
  have hy_ne : y ≠ z := fun heq ↦ by rw [heq, dist_self] at hdist_yz; linarith
  refine ⟨y, ⟨hr_sub hy_ball_z, hr_disj y hy_ball_z hy_ne⟩, ?_⟩
  rwa [dist_comm, hdist_yz]

private lemma countable_of_subset_ball_of_not_accPt {E : Set ℂ}
    (hsub : E ⊆ ball (0 : ℂ) 1) (hacc : ∀ z ∈ ball (0 : ℂ) 1, ¬ AccPt z (𝓟 E)) :
    E.Countable := by
  have hcov : E = ⋃ n : ℕ, E ∩ closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff]
    refine ⟨fun hzE ↦ ?_, fun ⟨_, hzE, _⟩ ↦ hzE⟩
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (hsub hzE)
    have hpos : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖z‖))
    refine ⟨n, hzE, ?_⟩
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt : 1 / ((n : ℝ) + 2) < 1 - ‖z‖ := by
      rw [div_lt_iff₀ hn2]
      have h1 := (div_lt_iff₀ hpos).mp hn
      nlinarith
    linarith
  rw [hcov]
  refine countable_iUnion fun n ↦ Set.Finite.countable ?_
  by_contra hinf
  have hrad_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  obtain ⟨z₀, hz₀_cb, hz₀_acc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact hinf
      (isCompact_closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2))) inter_subset_right
  exact hacc z₀ (closedBall_subset_ball hrad_lt hz₀_cb)
    (hz₀_acc.mono (principal_mono.mpr inter_subset_left))

private lemma not_accPt_zeroSet_of_differentiableOn {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hne : ¬ ∀ z ∈ ball (0 : ℂ) 1, F z = 0) :
    ∀ z ∈ ball (0 : ℂ) 1, ¬ AccPt z (𝓟 {w ∈ ball (0 : ℂ) 1 | F w = 0}) := by
  intro z₀ hz₀ hacc
  apply hne
  have han : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) := hF.analyticOnNhd isOpen_ball
  have hfreq : ∃ᶠ w in 𝓝[≠] z₀, F w = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rcases mem_nhdsWithin.mp hU with ⟨V, hV_open, hz₀V, hVU⟩
    obtain ⟨w, ⟨hwV, hwZ⟩, hw_ne⟩ := accPt_iff_nhds.mp hacc V (hV_open.mem_nhds hz₀V)
    exact ⟨w, hVU ⟨hwV, hw_ne⟩, hwZ.2⟩
  exact fun z hz ↦
    han.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hz₀ hfreq hz

private lemma subsingleton_of_isPreconnected_of_countable {M : Set ℂ}
    (hpre : IsPreconnected M) (hcnt : M.Countable) : M.Subsingleton := by
  intro x hx y hy
  have hre_pre : IsPreconnected (Complex.re '' M) :=
    hpre.image Complex.re Complex.continuous_re.continuousOn
  have hre_cnt : (Complex.re '' M).Countable := hcnt.image Complex.re
  have him_pre : IsPreconnected (Complex.im '' M) :=
    hpre.image Complex.im Complex.continuous_im.continuousOn
  have him_cnt : (Complex.im '' M).Countable := hcnt.image Complex.im
  have hx_re : x.re ∈ Complex.re '' M := mem_image_of_mem _ hx
  have hy_re : y.re ∈ Complex.re '' M := mem_image_of_mem _ hy
  have hx_im : x.im ∈ Complex.im '' M := mem_image_of_mem _ hx
  have hy_im : y.im ∈ Complex.im '' M := mem_image_of_mem _ hy
  have hre_eq : x.re = y.re := le_antisymm
    (Cardinal.Real.Icc_countable_iff.mp (hre_cnt.mono (hre_pre.Icc_subset hy_re hx_re)))
    (Cardinal.Real.Icc_countable_iff.mp (hre_cnt.mono (hre_pre.Icc_subset hx_re hy_re)))
  have him_eq : x.im = y.im := le_antisymm
    (Cardinal.Real.Icc_countable_iff.mp (him_cnt.mono (him_pre.Icc_subset hy_im hx_im)))
    (Cardinal.Real.Icc_countable_iff.mp (him_cnt.mono (him_pre.Icc_subset hx_im hy_im)))
  exact Complex.ext hre_eq him_eq

/-- Removable-singularity + maximum-modulus extension across an isolated subset `E` of
`Metric.ball (0 : ℂ) 1`: any holomorphic map `wU` sending `Metric.ball (0 : ℂ) 1 \ E` into
`Metric.ball (0 : ℂ) 1` extends to an analytic self-map `φ` agreeing with `wU` off `E`. -/
private lemma exists_analyticSelfMap_ext_of_not_accPt {E : Set ℂ}
    (hacc : ∀ z ∈ ball (0 : ℂ) 1, ¬ AccPt z (𝓟 E))
    {wU : ℂ → ℂ} (hwU_diff : DifferentiableOn ℂ wU (ball (0 : ℂ) 1 \ E))
    (hwU_maps : MapsTo wU (ball (0 : ℂ) 1 \ E) (ball (0 : ℂ) 1)) :
    ∃ φ : ℂ → ℂ, IsAnalyticSelfMap φ ∧ EqOn φ wU (ball (0 : ℂ) 1 \ E) := by
  let U : Set ℂ := ball (0 : ℂ) 1 \ E
  have hU_open : IsOpen U := isOpen_ball_diff_of_not_accPt hacc
  have hU_dense : ball (0 : ℂ) 1 ⊆ closure U := subset_closure_ball_diff_of_not_accPt hacc
  let φ : ℂ → ℂ := fun z ↦
    by classical exact if z ∈ E then limUnder (𝓝[≠] z) wU else wU z
  have hφ_eq_on_U : EqOn φ wU U := fun x hx ↦ by
    dsimp only [φ]
    split_ifs with h
    · exact absurd h hx.2
    · rfl
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := by
    intro z₀ hz₀
    by_cases hz₀E : z₀ ∈ E
    · obtain ⟨r, hr, hr_sub, hr_disj⟩ :=
        exists_ball_punctured_disjoint_of_not_accPt hz₀ (hacc z₀ hz₀)
      have hB_nhds : ball z₀ r ∈ 𝓝 z₀ := ball_mem_nhds z₀ hr
      have hpunct_sub : ball z₀ r \ {z₀} ⊆ U := fun y ⟨hy_ball, hy_ne⟩ ↦
        ⟨hr_sub hy_ball, hr_disj y hy_ball hy_ne⟩
      have hbdd : BddAbove (norm ∘ wU '' (ball z₀ r \ {z₀})) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        exact (mem_ball_zero_iff.mp (hwU_maps (hpunct_sub hy))).le
      have hrem : DifferentiableOn ℂ (Function.update wU z₀ (limUnder (𝓝[≠] z₀) wU)) (ball z₀ r) :=
        Complex.differentiableOn_update_limUnder_of_bddAbove hB_nhds
          (hwU_diff.mono hpunct_sub) hbdd
      have hcongr : EqOn φ (Function.update wU z₀ (limUnder (𝓝[≠] z₀) wU)) (ball z₀ r) := by
        intro y hy
        rcases eq_or_ne y z₀ with rfl | hne
        · dsimp only [φ]
          split_ifs
          exact (Function.update_self y _ wU).symm
        · have hy_notE : y ∉ E := hr_disj y hy hne
          dsimp only [φ]
          split_ifs
          exact (Function.update_of_ne hne _ wU).symm
      exact ((hrem.congr hcongr).differentiableAt hB_nhds).differentiableWithinAt
    · have hz₀U : z₀ ∈ U := ⟨hz₀, hz₀E⟩
      have hd : DifferentiableAt ℂ wU z₀ := hwU_diff.differentiableAt (hU_open.mem_nhds hz₀U)
      have hev : φ =ᶠ[𝓝 z₀] wU :=
        Filter.eventually_of_mem (hU_open.mem_nhds hz₀U) fun y hy ↦ hφ_eq_on_U hy
      exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  have hφ_le_one : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ ≤ 1 := by
    intro z hz
    by_contra! hgt
    have hcont : ContinuousAt (fun y ↦ ‖φ y‖) z :=
      (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt.norm
    have hnhds : {y : ℂ | 1 < ‖φ y‖} ∈ 𝓝 z := hcont.preimage_mem_nhds (Ioi_mem_nhds hgt)
    obtain ⟨x, hx_gt, hxU⟩ := mem_closure_iff_nhds.mp (hU_dense hz) _ hnhds
    have hx_lt : ‖φ x‖ < 1 := by
      rw [hφ_eq_on_U hxU]
      exact mem_ball_zero_iff.mp (hwU_maps hxU)
    exact not_lt_of_gt hx_gt hx_lt
  have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    by_contra hnot
    have hex : ∃ z₀ ∈ ball (0 : ℂ) 1, φ z₀ ∉ ball (0 : ℂ) 1 := by
      by_contra! hall
      exact hnot hall
    rcases hex with ⟨z₀, hz₀, hz₀_out⟩
    have hz₀_norm : ‖φ z₀‖ = 1 :=
      le_antisymm (hφ_le_one z₀ hz₀) (not_lt.mp (mt mem_ball_zero_iff.mpr hz₀_out))
    have hmax : IsMaxOn (norm ∘ φ) (ball (0 : ℂ) 1) z₀ := fun z hz ↦ by
      change ‖φ z‖ ≤ ‖φ z₀‖
      rw [hz₀_norm]
      exact hφ_le_one z hz
    have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hφ_diff hz₀ hmax
    obtain ⟨x₀, hx₀U, -⟩ :=
      Metric.mem_closure_iff.mp (hU_dense (mem_ball_self zero_lt_one)) 1 zero_lt_one
    have hx₀_lt : ‖φ x₀‖ < 1 := by
      rw [hφ_eq_on_U hx₀U]
      exact mem_ball_zero_iff.mp (hwU_maps hx₀U)
    have hx₀_eq : φ x₀ = φ z₀ := heq hx₀U.1
    rw [hx₀_eq, hz₀_norm] at hx₀_lt
    exact lt_irrefl 1 hx₀_lt
  exact ⟨φ, ⟨hφ_diff, hφ_maps⟩, hφ_eq_on_U⟩

end PrivateHelpers

/-! ### 1. Dual Evaluation-Preservation Criterion -/

section DualEvaluationCriterion

/-- Dual evaluation-preservation characterization of composition operators on a normed space `A` of
analytic functions on `Metric.ball (0 : ℂ) 1`: assuming all interior point-evaluation functionals
are continuous on `A` and there exist a nonzero `g : A`, an element `ψg : A`, and an analytic
univalent map `ψ` on `Metric.ball (0 : ℂ) 1` satisfying `ψg z = ψ z * g z` on
`Metric.ball (0 : ℂ) 1`, a continuous linear operator `T : A →L[ℂ] A` is a composition operator if
and only if `T`'s dual action sends interior point evaluations outside some countable subset
`S ⊆ Metric.ball (0 : ℂ) 1` without interior accumulation points to interior point evaluations. -/
theorem isCompositionOp_iff_dual_maps_eval_outside_countable
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [FunLike A ℂ ℂ] [IsAnalyticDiskSpace A]
    (heval : ∀ z ∈ ball (0 : ℂ) 1, Continuous (fun f : A ↦ f z))
    (huniv : ∃ (g ψg : A) (ψ : ℂ → ℂ), g ≠ 0 ∧ DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) ∧
      Set.InjOn ψ (ball (0 : ℂ) 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, ψg z = ψ z * g z)
    (T : A →L[ℂ] A) :
    IsCompositionOp T ↔
      ∃ S : Set ℂ, S ⊆ ball (0 : ℂ) 1 ∧ S.Countable ∧
        (∀ z ∈ ball (0 : ℂ) 1, ¬ AccPt z (𝓟 S)) ∧
        ∀ x : ℂ, (hx : x ∈ ball (0 : ℂ) 1) → x ∉ S →
          ∃ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1),
            (diskEvalCLM heval x hx).comp T = diskEvalCLM heval w hw := by
  constructor
  · rintro ⟨φ, hφ, hTφ⟩
    refine ⟨∅, empty_subset _, countable_empty, fun z _ ↦ not_accPt_empty z, fun x hx _ ↦ ?_⟩
    exact ⟨φ x, hφ.apply_mem hx, ContinuousLinearMap.ext fun f ↦ hTφ f x hx⟩
  · rintro ⟨S, _, hS_cnt, hS_acc, hdual⟩
    rcases huniv with ⟨g, ψg, ψ, hg0, hψ_diff, hψ_inj, hψg⟩
    by_cases hTg0 : T g = 0
    · -- Degenerate case `T g = 0`: values of `T` off `S` come from the countable zero set of `g`.
      have hg_not_zero : ¬ ∀ w ∈ ball (0 : ℂ) 1, g w = 0 := fun hall ↦
        hg0 (IsAnalyticDiskSpace.ext_ball fun w hw ↦
          (hall w hw).trans (IsAnalyticDiskSpace.zero_apply_of_mem hw).symm)
      let Zg : Set ℂ := {w ∈ ball (0 : ℂ) 1 | g w = 0}
      have hZg_cnt : Zg.Countable :=
        countable_of_subset_ball_of_not_accPt (fun _ hw ↦ hw.1)
          (not_accPt_zeroSet_of_differentiableOn (IsAnalyticDiskSpace.differentiableOn g)
            hg_not_zero)
      have h0_cl : (0 : ℂ) ∈ closure (ball (0 : ℂ) 1 \ S) :=
        subset_closure_ball_diff_of_not_accPt hS_acc (mem_ball_self zero_lt_one)
      obtain ⟨x₀, ⟨hx₀_ball, hx₀_notS⟩, -⟩ := Metric.mem_closure_iff.mp h0_cl 1 zero_lt_one
      obtain ⟨c, hc_ball, hc_eq⟩ := hdual x₀ hx₀_ball hx₀_notS
      have hc_apply : ∀ f : A, T f x₀ = f c := fun f ↦ by simpa using DFunLike.congr_fun hc_eq f
      refine ⟨fun _ ↦ c, IsAnalyticSelfMap.const hc_ball, fun f z hz ↦ ?_⟩
      have himg_sub : (T f) '' ball (0 : ℂ) 1 ⊆ (T f) '' S ∪ f '' Zg := by
        rintro _ ⟨x, hx_ball, rfl⟩
        by_cases hxS : x ∈ S
        · exact Or.inl (mem_image_of_mem (T f) hxS)
        · obtain ⟨wx, hwx_ball, hwx_eq⟩ := hdual x hx_ball hxS
          have hwx_apply : ∀ u : A, T u x = u wx := fun u ↦ by
            simpa using DFunLike.congr_fun hwx_eq u
          have hwx_Zg : wx ∈ Zg := ⟨hwx_ball, by
            rw [← hwx_apply g, hTg0, IsAnalyticDiskSpace.zero_apply_of_mem hx_ball]⟩
          rw [hwx_apply f]
          exact Or.inr (mem_image_of_mem f hwx_Zg)
      have himg_cnt : ((T f) '' ball (0 : ℂ) 1).Countable :=
        ((hS_cnt.image (T f)).union (hZg_cnt.image f)).mono himg_sub
      have himg_pre : IsPreconnected ((T f) '' ball (0 : ℂ) 1) :=
        (convex_ball (0 : ℂ) 1).isPreconnected.image (T f)
          (IsAnalyticDiskSpace.continuousOn (T f))
      exact (subsingleton_of_isPreconnected_of_countable himg_pre himg_cnt
        (mem_image_of_mem (T f) hz) (mem_image_of_mem (T f) hx₀_ball)).trans (hc_apply f)
    · -- Generic case `T g ≠ 0`: recover `φ` holomorphically on `𝔻 \ (S ∪ Z(T g))` via `ψ⁻¹`.
      have hTg_not_zero : ¬ ∀ z ∈ ball (0 : ℂ) 1, T g z = 0 := fun hall ↦
        hTg0 (IsAnalyticDiskSpace.ext_ball fun z hz ↦
          (hall z hz).trans (IsAnalyticDiskSpace.zero_apply_of_mem hz).symm)
      let Z : Set ℂ := {z ∈ ball (0 : ℂ) 1 | T g z = 0}
      have hZ_acc : ∀ z ∈ ball (0 : ℂ) 1, ¬ AccPt z (𝓟 Z) :=
        not_accPt_zeroSet_of_differentiableOn (IsAnalyticDiskSpace.differentiableOn (T g))
          hTg_not_zero
      let S' : Set ℂ := S ∪ Z
      have hS'_acc : ∀ z ∈ ball (0 : ℂ) 1, ¬ AccPt z (𝓟 S') := fun z hz ↦
        not_accPt_union_of_ball hz (hS_acc z hz) (hZ_acc z hz)
      let U : Set ℂ := ball (0 : ℂ) 1 \ S'
      have hU_dense : ball (0 : ℂ) 1 ⊆ closure U := subset_closure_ball_diff_of_not_accPt hS'_acc
      let q : ℂ → ℂ := fun x ↦ T ψg x / T g x
      have hq_diff : DifferentiableOn ℂ q U :=
        ((IsAnalyticDiskSpace.differentiableOn (T ψg)).mono sdiff_subset).div
          ((IsAnalyticDiskSpace.differentiableOn (T g)).mono sdiff_subset)
          (fun x hx h0 ↦ hx.2 (Or.inr ⟨hx.1, h0⟩))
      let wU : ℂ → ℂ := fun x ↦ Function.invFunOn ψ (ball (0 : ℂ) 1) (q x)
      have hwU_spec : ∀ x ∈ U,
          wU x ∈ ball (0 : ℂ) 1 ∧ q x = ψ (wU x) ∧ ∀ f : A, T f x = f (wU x) := by
        intro x ⟨hx_ball, hx_notS'⟩
        have hx_notS : x ∉ S := fun hxS ↦ hx_notS' (Or.inl hxS)
        have hx_Tg : T g x ≠ 0 := fun h0 ↦ hx_notS' (Or.inr ⟨hx_ball, h0⟩)
        obtain ⟨w₀, hw₀_ball, hw₀_eq⟩ := hdual x hx_ball hx_notS
        have hw₀_apply : ∀ f : A, T f x = f w₀ := fun f ↦ by
          simpa using DFunLike.congr_fun hw₀_eq f
        have hgw₀ : g w₀ ≠ 0 := by rwa [← hw₀_apply g]
        have hqx : q x = ψ w₀ := by
          dsimp only [q]
          rw [hw₀_apply ψg, hw₀_apply g, hψg w₀ hw₀_ball, mul_div_cancel_right₀ _ hgw₀]
        have hwUx : wU x = w₀ := by
          dsimp only [wU]
          rw [hqx]
          exact hψ_inj.leftInvOn_invFunOn hw₀_ball
        rw [hwUx]
        exact ⟨hw₀_ball, hqx, hw₀_apply⟩
      have hq_maps : MapsTo q U (ψ '' ball (0 : ℂ) 1) := fun x hx ↦
        ⟨wU x, (hwU_spec x hx).1, (hwU_spec x hx).2.1.symm⟩
      have hwU_diff : DifferentiableOn ℂ wU U :=
        (DifferentiableOn.invFunOn hψ_diff isOpen_ball hψ_inj).comp hq_diff hq_maps
      obtain ⟨φ, hφ_self, hφ_eq_on_U⟩ := exists_analyticSelfMap_ext_of_not_accPt hS'_acc hwU_diff
        (fun x hx ↦ (hwU_spec x hx).1)
      refine ⟨φ, hφ_self, fun f z hz ↦ ?_⟩
      have hcont₁ : ContinuousAt (T f) z :=
        ((IsAnalyticDiskSpace.differentiableOn (T f)).differentiableAt
          (isOpen_ball.mem_nhds hz)).continuousAt
      have hcont₂ : ContinuousAt (fun y ↦ f (φ y)) z :=
        (((IsAnalyticDiskSpace.differentiableOn f).comp hφ_self.1 hφ_self.2).differentiableAt
          (isOpen_ball.mem_nhds hz)).continuousAt
      have : (𝓝[U] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hU_dense hz)
      have hev : (fun y ↦ f (φ y)) =ᶠ[𝓝[U] z] (T f : ℂ → ℂ) := by
        filter_upwards [self_mem_nhdsWithin] with x hxU
        rw [hφ_eq_on_U hxU]
        exact ((hwU_spec x hxU).2.2 f).symm
      exact tendsto_nhds_unique hcont₁.continuousWithinAt
        (Filter.Tendsto.congr' hev hcont₂.continuousWithinAt)

end DualEvaluationCriterion

/-! ### 2. Even $H^\infty(\mathbb{D})$ Counterexample Without `g ≠ 0` -/

section EvenHInftyCounterexample

private lemma neg_mem_ball_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : -z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_neg]
  exact mem_ball_zero_iff.mp hz

/-- Closed `ℂ`-submodule of `Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` consisting of
bounded holomorphic functions on `Metric.ball (0 : ℂ) 1` satisfying `f (-z) = f z` on
`Metric.ball (0 : ℂ) 1`. -/
def evenHInftySubmodule : Submodule ℂ (Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) where
  carrier := {F | ∀ z ∈ ball (0 : ℂ) 1,
    Complex.bcfZeroExtend F.1 (-z) = Complex.bcfZeroExtend F.1 z}
  zero_mem' z hz := by
    simp [Complex.bcfZeroExtend_of_mem _ hz,
      Complex.bcfZeroExtend_of_mem _ (neg_mem_ball_zero hz)]
  add_mem' {F G} hF hG z hz := by
    rw [Complex.bcfZeroExtend_add_of_mem F G (neg_mem_ball_zero hz),
      Complex.bcfZeroExtend_add_of_mem F G hz, hF z hz, hG z hz]
  smul_mem' c {F} hF z hz := by
    rw [Complex.bcfZeroExtend_smul_of_mem c F (neg_mem_ball_zero hz),
      Complex.bcfZeroExtend_smul_of_mem c F hz, hF z hz]

/-- Membership characterization for `evenHInftySubmodule`. -/
@[simp, grind =]
theorem mem_evenHInftySubmodule_iff {F : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} :
    F ∈ evenHInftySubmodule ↔
      ∀ z ∈ ball (0 : ℂ) 1,
        Complex.bcfZeroExtend F.1 (-z) = Complex.bcfZeroExtend F.1 z :=
  Iff.rfl

/-- `evenHInftySubmodule` is norm-closed in `Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`. -/
theorem isClosed_evenHInftySubmodule :
    IsClosed (evenHInftySubmodule : Set (Complex.HInftyBanachAlg (ball (0 : ℂ) 1))) := by
  have hcar : (evenHInftySubmodule : Set (Complex.HInftyBanachAlg (ball (0 : ℂ) 1))) =
      ⋂ z : ball (0 : ℂ) 1,
        {F : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) |
          F.1 ⟨-z.1, neg_mem_ball_zero z.2⟩ = F.1 z} := by
    ext F
    simp only [SetLike.mem_coe, mem_evenHInftySubmodule_iff, mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h ⟨z, hz⟩ ↦ ?_, fun h z hz ↦ ?_⟩
    · simpa [Complex.bcfZeroExtend_of_mem F.1 hz,
        Complex.bcfZeroExtend_of_mem F.1 (neg_mem_ball_zero hz)] using h z hz
    · simpa [Complex.bcfZeroExtend_of_mem F.1 hz,
        Complex.bcfZeroExtend_of_mem F.1 (neg_mem_ball_zero hz)] using h ⟨z, hz⟩
  rw [hcar]
  refine isClosed_iInter fun z : ball (0 : ℂ) 1 ↦ ?_
  let zn : ball (0 : ℂ) 1 := ⟨-z.1, neg_mem_ball_zero z.2⟩
  exact isClosed_eq
    ((BoundedContinuousFunction.evalCLM ℂ zn).continuous.comp continuous_subtype_val)
    ((BoundedContinuousFunction.evalCLM ℂ z).continuous.comp continuous_subtype_val)

/-- The Banach space of even bounded holomorphic functions on `Metric.ball (0 : ℂ) 1`. -/
structure EvenHInftySubspace where
  /-- Underlying element of `Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`. -/
  toHInfty : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)
  /-- Even symmetry `f (-z) = f z` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
  even_on_ball' : toHInfty ∈ evenHInftySubmodule

namespace EvenHInftySubspace

/-- Function-like coercion evaluating `f : EvenHInftySubspace` on `ℂ` via zero-extension outside
`Metric.ball (0 : ℂ) 1`. -/
instance instFunLike : FunLike EvenHInftySubspace ℂ ℂ where
  coe f := Complex.bcfZeroExtend f.toHInfty.1
  coe_injective f g h := by
    cases f with | mk F hF =>
      cases g with | mk G hG =>
        congr; apply Subtype.ext; ext ⟨z, hz⟩
        simpa [Complex.bcfZeroExtend_of_mem F.1 hz,
          Complex.bcfZeroExtend_of_mem G.1 hz] using congrFun h z

/-- Definitional unfolding of function application on `EvenHInftySubspace`. -/
theorem coe_def (f : EvenHInftySubspace) (z : ℂ) :
    f z = Complex.bcfZeroExtend f.toHInfty.1 z := rfl

/-- Extensionality via `toHInfty` equality. -/
theorem ext_toHInfty {f g : EvenHInftySubspace} (h : f.toHInfty = g.toHInfty) : f = g := by
  cases f; cases g; congr

/-- Extensionality on `Metric.ball (0 : ℂ) 1` for `EvenHInftySubspace`. -/
theorem ext_on_ball {f g : EvenHInftySubspace} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  apply ext_toHInfty; apply Subtype.ext; ext ⟨z, hz⟩
  simpa [coe_def, Complex.bcfZeroExtend_of_mem _ hz] using h z hz

/-- Even symmetry `f (-z) = f z` on `Metric.ball (0 : ℂ) 1`. -/
theorem even_apply_of_mem (f : EvenHInftySubspace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f (-z) = f z := f.even_on_ball' z hz

/-- Holomorphicity of `f : EvenHInftySubspace` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : EvenHInftySubspace) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.toHInfty.2

/-- Zero element of `EvenHInftySubspace`. -/
instance instZero : Zero EvenHInftySubspace := ⟨⟨0, evenHInftySubmodule.zero_mem⟩⟩

/-- Addition on `EvenHInftySubspace`. -/
instance instAdd : Add EvenHInftySubspace :=
  ⟨fun f g ↦ ⟨f.toHInfty + g.toHInfty, evenHInftySubmodule.add_mem f.2 g.2⟩⟩

/-- Negation on `EvenHInftySubspace`. -/
instance instNeg : Neg EvenHInftySubspace :=
  ⟨fun f ↦ ⟨-f.toHInfty, evenHInftySubmodule.neg_mem f.2⟩⟩

/-- Subtraction on `EvenHInftySubspace`. -/
instance instSub : Sub EvenHInftySubspace :=
  ⟨fun f g ↦ ⟨f.toHInfty - g.toHInfty, evenHInftySubmodule.sub_mem f.2 g.2⟩⟩

/-- Complex scalar multiplication on `EvenHInftySubspace`. -/
instance instSMulComplex : SMul ℂ EvenHInftySubspace :=
  ⟨fun c f ↦ ⟨c • f.toHInfty, evenHInftySubmodule.smul_mem c f.2⟩⟩

/-- Additive commutative group structure on `EvenHInftySubspace`. -/
instance instAddCommGroup : AddCommGroup EvenHInftySubspace where
  add_assoc _ _ _ := ext_toHInfty (add_assoc _ _ _)
  zero_add _ := ext_toHInfty (zero_add _)
  add_zero _ := ext_toHInfty (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext_toHInfty (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext_toHInfty (sub_eq_add_neg _ _)
  add_comm _ _ := ext_toHInfty (add_comm _ _)

/-- Normed additive commutative group structure on `EvenHInftySubspace` induced isometrically from
`Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`. -/
instance instNormedAddCommGroup : NormedAddCommGroup EvenHInftySubspace where
  toAddCommGroup := instAddCommGroup
  norm f := ‖f.toHInfty‖
  dist f g := dist f.toHInfty g.toHInfty
  dist_self f := dist_self f.toHInfty
  dist_comm f g := dist_comm f.toHInfty g.toHInfty
  dist_triangle f g h := dist_triangle f.toHInfty g.toHInfty h.toHInfty
  eq_of_dist_eq_zero h := ext_toHInfty (eq_of_dist_eq_zero h)
  dist_eq f g := by
    change dist f.toHInfty g.toHInfty = ‖-f.toHInfty + g.toHInfty‖
    rw [dist_comm, dist_eq_norm, sub_eq_neg_add, add_comm]

/-- Complex normed vector space structure on `EvenHInftySubspace`. -/
instance instNormedSpaceComplex : NormedSpace ℂ EvenHInftySubspace where
  one_smul _ := ext_toHInfty (one_smul _ _)
  mul_smul _ _ _ := ext_toHInfty (mul_smul _ _ _)
  smul_zero _ := ext_toHInfty (smul_zero _)
  smul_add _ _ _ := ext_toHInfty (smul_add _ _ _)
  add_smul _ _ _ := ext_toHInfty (add_smul _ _ _)
  zero_smul _ := ext_toHInfty (zero_smul ℂ _)
  norm_smul_le c f := norm_smul_le c f.toHInfty

@[simp, grind =] theorem toHInfty_zero : (0 : EvenHInftySubspace).toHInfty = 0 := rfl
@[simp, grind =] theorem toHInfty_add (f g : EvenHInftySubspace) :
    (f + g).toHInfty = f.toHInfty + g.toHInfty := rfl
@[simp, grind =] theorem toHInfty_sub (f g : EvenHInftySubspace) :
    (f - g).toHInfty = f.toHInfty - g.toHInfty := rfl
@[simp, grind =] theorem toHInfty_smul (c : ℂ) (f : EvenHInftySubspace) :
    (c • f).toHInfty = c • f.toHInfty := rfl
/-- Norm compatibility `‖f.toHInfty‖ = ‖f‖` on `EvenHInftySubspace`. -/
theorem norm_toHInfty (f : EvenHInftySubspace) : ‖f.toHInfty‖ = ‖f‖ := rfl

@[simp, grind =]
theorem norm_coe_toHInfty (f : EvenHInftySubspace) : ‖f.toHInfty.1‖ = ‖f‖ := rfl

/-- Pointwise norm bound `‖f z‖ ≤ ‖f‖` for `f : EvenHInftySubspace` and `z : ℂ`. -/
theorem norm_apply_le (f : EvenHInftySubspace) (z : ℂ) : ‖f z‖ ≤ ‖f‖ :=
  Complex.norm_bcfZeroExtend_le_norm f.toHInfty z

/-- Isometric `ℂ`-linear equivalence between `EvenHInftySubspace` and `evenHInftySubmodule`. -/
def equivSubmodule : EvenHInftySubspace ≃ₗᵢ[ℂ] evenHInftySubmodule where
  toFun f := ⟨f.toHInfty, f.even_on_ball'⟩
  invFun g := ⟨g.1, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Completeness of `EvenHInftySubspace` as an isometric copy of the closed subspace
`evenHInftySubmodule` of `Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`. -/
instance instCompleteSpace : CompleteSpace EvenHInftySubspace := by
  have : CompleteSpace evenHInftySubmodule := isClosed_evenHInftySubmodule.completeSpace_coe
  exact (completeSpace_iff_isComplete_range
    equivSubmodule.isometry.isUniformEmbedding.isUniformInducing).mpr
    (by rw [equivSubmodule.surjective.range_eq]; exact isComplete_univ)

/-- `EvenHInftySubspace` is a normed space of analytic functions on the open unit disc. -/
instance instIsAnalyticDiskSpace : IsAnalyticDiskSpace EvenHInftySubspace where
  differentiableOn := differentiableOn
  ext_ball := ext_on_ball
  add_apply_of_mem f g _ hz := Complex.bcfZeroExtend_add_of_mem f.toHInfty g.toHInfty hz
  smul_apply_of_mem c f _ hz := Complex.bcfZeroExtend_smul_of_mem c f.toHInfty hz

/-- Continuity of point evaluations on `EvenHInftySubspace` at points of `Metric.ball (0 : ℂ) 1`. -/
theorem continuous_eval {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Continuous (fun f : EvenHInftySubspace ↦ f z) := by
  rw [Metric.continuous_iff]
  intro f ε hε
  refine ⟨ε, hε, fun g hgf ↦ ?_⟩
  rw [dist_eq_norm] at hgf ⊢
  rw [← IsAnalyticDiskSpace.sub_apply_of_mem g f hz]
  exact (norm_apply_le (g - f) z).trans_lt hgf

/-- Construct an element of `EvenHInftySubspace` from a bounded holomorphic function on
`Metric.ball (0 : ℂ) 1` satisfying `g (-z) = g z` on `Metric.ball (0 : ℂ) 1`. -/
def mkOfBoundedEven {g : ℂ → ℂ} (hg : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g)
    (heven : ∀ z ∈ ball (0 : ℂ) 1, g (-z) = g z) : EvenHInftySubspace where
  toHInfty := Complex.toHInftyBanachAlg hg
  even_on_ball' z hz := by
    rw [Complex.bcfZeroExtend_of_mem _ (neg_mem_ball_zero hz),
      Complex.bcfZeroExtend_of_mem _ hz,
      Complex.coe_toHInftyBanachAlg_apply, Complex.coe_toHInftyBanachAlg_apply]
    exact heven z hz

@[simp, grind =]
theorem mkOfBoundedEven_apply_of_mem {g : ℂ → ℂ}
    (hg : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g)
    (heven : ∀ z ∈ ball (0 : ℂ) 1, g (-z) = g z) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfBoundedEven hg heven z = g z := by
  change Complex.bcfZeroExtend (Complex.toHInftyBanachAlg hg).1 z = g z
  rw [Complex.bcfZeroExtend_of_mem _ hz, Complex.coe_toHInftyBanachAlg_apply]

/-- The even monomial `z ↦ z ^ (2 * n)` in `EvenHInftySubspace`. -/
def evenMonomial (n : ℕ) : EvenHInftySubspace :=
  mkOfBoundedEven (g := fun z : ℂ ↦ z ^ (2 * n))
    (Complex.isBoundedHolomorphicOn_iff.mpr
      ⟨(differentiable_pow (2 * n)).differentiableOn, 1, zero_le_one, fun z hz ↦ by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le⟩)
    (fun z _ ↦ by rw [pow_mul, neg_sq, ← pow_mul])

@[simp, grind =]
theorem evenMonomial_apply_of_mem (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    evenMonomial n z = z ^ (2 * n) :=
  mkOfBoundedEven_apply_of_mem _ _ hz

/-- Nontriviality of `EvenHInftySubspace` (`evenMonomial 0 ≠ 0`). -/
instance instNontrivial : Nontrivial EvenHInftySubspace where
  exists_pair_ne := ⟨evenMonomial 0, 0, fun h ↦ by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hev := DFunLike.congr_fun h 0
    rw [evenMonomial_apply_of_mem 0 h0, IsAnalyticDiskSpace.zero_apply_of_mem h0] at hev
    norm_num at hev⟩

end EvenHInftySubspace

private lemma cpow_half_sq (u : ℂ) : (u ^ (1 / 2 : ℂ)) ^ 2 = u := by
  by_cases hu : u = 0
  · subst hu
    rw [Complex.zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0), zero_pow two_ne_zero]
  · rw [Complex.cpow_def_of_ne_zero hu, sq, ← Complex.exp_add,
      show Complex.log u * (1 / 2) + Complex.log u * (1 / 2) = Complex.log u by ring,
      Complex.exp_log hu]

private lemma norm_cpow_half (u : ℂ) : ‖u ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖u‖ := by
  have hsq : ‖u ^ (1 / 2 : ℂ)‖ ^ 2 = ‖u‖ := by rw [← norm_pow, cpow_half_sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma cpow_half_mem_ball {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    u ^ (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_cpow_half]
  simpa using Real.sqrt_lt_sqrt (norm_nonneg u) (mem_ball_zero_iff.mp hu)

private lemma differentiableOn_even_comp_cpow_half (f : EvenHInftySubspace) :
    DifferentiableOn ℂ (fun u : ℂ ↦ f (u ^ (1 / 2 : ℂ))) (ball (0 : ℂ) 1) := by
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds (0 : ℂ) zero_lt_one)]
  constructor
  · intro u₀ ⟨hu₀_ball, hu₀_ne⟩
    have hu₀ : u₀ ≠ 0 := mem_compl_singleton_iff.mp hu₀_ne
    let σ : ℂ → ℂ := fun u ↦ (u₀⁻¹ * u) ^ (1 / 2 : ℂ) * u₀ ^ (1 / 2 : ℂ)
    have h1_slit : u₀⁻¹ * u₀ ∈ Complex.slitPlane := by
      rw [inv_mul_cancel₀ hu₀]
      exact Complex.one_mem_slitPlane
    have hσ_diff : DifferentiableAt ℂ σ u₀ :=
      ((differentiableAt_id.const_mul u₀⁻¹).cpow_const h1_slit).mul_const (u₀ ^ (1 / 2 : ℂ))
    have hσ_sq : ∀ u : ℂ, (σ u) ^ 2 = (u ^ (1 / 2 : ℂ)) ^ 2 := fun u ↦ by
      dsimp only [σ]
      rw [mul_pow, cpow_half_sq, cpow_half_sq, cpow_half_sq]
      field_simp [hu₀]
    have hσ_mem : σ u₀ ∈ ball (0 : ℂ) 1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hσ_sq u₀) with hpos | hneg
      · rw [hpos]; exact cpow_half_mem_ball hu₀_ball
      · rw [hneg]; exact neg_mem_ball_zero (cpow_half_mem_ball hu₀_ball)
    have hf_diff : DifferentiableAt ℂ f (σ u₀) :=
      f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hσ_mem)
    have hcomp_diff : DifferentiableAt ℂ (fun u ↦ f (σ u)) u₀ := hf_diff.comp u₀ hσ_diff
    have hev : (fun u ↦ f (u ^ (1 / 2 : ℂ))) =ᶠ[𝓝 u₀] (fun u ↦ f (σ u)) := by
      filter_upwards [isOpen_ball.mem_nhds hu₀_ball] with u hu
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hσ_sq u) with hpos | hneg
      · rw [hpos]
      · rw [hneg, f.even_apply_of_mem (cpow_half_mem_ball hu)]
    exact (hcomp_diff.congr_of_eventuallyEq hev).differentiableWithinAt
  · have hsqrt_cont : ContinuousAt (fun u : ℂ ↦ u ^ (1 / 2 : ℂ)) 0 := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε ^ 2, sq_pos_of_pos hε, fun u hu ↦ ?_⟩
      rw [Complex.zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0), dist_zero_right, norm_cpow_half]
      rw [dist_zero_right] at hu
      exact (Real.sqrt_lt_sqrt (norm_nonneg u) hu).trans_eq (Real.sqrt_sq hε.le)
    have hf0_cont : ContinuousAt f ((0 : ℂ) ^ (1 / 2 : ℂ)) := by
      rw [Complex.zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0)]
      exact (f.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).continuousAt
    exact ContinuousAt.comp (g := ⇑f) (f := fun u : ℂ ↦ u ^ (1 / 2 : ℂ)) hf0_cont hsqrt_cont

private lemma half_sq_sub_quarter_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (z ^ 2 - 1 / 4) / 2 ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  have htri : ‖z ^ 2 - (1 / 4 : ℂ)‖ ≤ ‖z‖ ^ 2 + 1 / 4 := by
    calc ‖z ^ 2 - (1 / 4 : ℂ)‖
        ≤ ‖z ^ 2‖ + ‖(1 / 4 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ 2 + 1 / 4 := by norm_num
  have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  linarith

private def evenShiftFun (f : EvenHInftySubspace) : EvenHInftySubspace :=
  EvenHInftySubspace.mkOfBoundedEven
    (g := fun z : ℂ ↦ f (((z ^ 2 - 1 / 4) / 2) ^ (1 / 2 : ℂ)))
    (Complex.isBoundedHolomorphicOn_iff.mpr
      ⟨(differentiableOn_even_comp_cpow_half f).comp
          (((differentiable_pow 2).sub_const (1 / 4 : ℂ)).div_const (2 : ℂ)).differentiableOn
          (fun _ hz ↦ half_sq_sub_quarter_mem_ball hz),
        ‖f‖, norm_nonneg f, fun _ _ ↦ f.norm_apply_le _⟩)
    (fun _ _ ↦ by simp only [neg_sq])

private lemma evenShiftFun_apply_of_mem (f : EvenHInftySubspace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    evenShiftFun f z = f (((z ^ 2 - 1 / 4) / 2) ^ (1 / 2 : ℂ)) :=
  EvenHInftySubspace.mkOfBoundedEven_apply_of_mem _ _ hz

/-- Continuous linear operator `evenShiftOp : EvenHInftySubspace →L[ℂ] EvenHInftySubspace` sending
an even bounded holomorphic function `f` on `Metric.ball (0 : ℂ) 1` to
`z ↦ f (((z ^ 2 - 1 / 4) / 2) ^ (1 / 2 : ℂ))`. -/
def evenShiftOp : EvenHInftySubspace →L[ℂ] EvenHInftySubspace :=
  LinearMap.mkContinuous
    { toFun := evenShiftFun
      map_add' := fun f g ↦ EvenHInftySubspace.ext_on_ball fun z hz ↦ by
        have hw : ((z ^ 2 - 1 / 4) / 2) ^ (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 :=
          cpow_half_mem_ball (half_sq_sub_quarter_mem_ball hz)
        rw [evenShiftFun_apply_of_mem _ hz, IsAnalyticDiskSpace.add_apply_of_mem f g hw,
          IsAnalyticDiskSpace.add_apply_of_mem (evenShiftFun f) (evenShiftFun g) hz,
          evenShiftFun_apply_of_mem f hz, evenShiftFun_apply_of_mem g hz]
      map_smul' := fun c f ↦ EvenHInftySubspace.ext_on_ball fun z hz ↦ by
        have hw : ((z ^ 2 - 1 / 4) / 2) ^ (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 :=
          cpow_half_mem_ball (half_sq_sub_quarter_mem_ball hz)
        rw [evenShiftFun_apply_of_mem _ hz, RingHom.id_apply,
          IsAnalyticDiskSpace.smul_apply_of_mem c f hw,
          IsAnalyticDiskSpace.smul_apply_of_mem c (evenShiftFun f) hz,
          evenShiftFun_apply_of_mem f hz] }
    1 fun f ↦ by
      rw [one_mul]
      change ‖(evenShiftFun f).toHInfty.1‖ ≤ ‖f‖
      exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun ⟨z, hz⟩ ↦ by
        have hval : (evenShiftFun f).toHInfty.1 ⟨z, hz⟩ =
            f (((z ^ 2 - 1 / 4) / 2) ^ (1 / 2 : ℂ)) := rfl
        rw [hval]
        exact f.norm_apply_le _

@[simp, grind =]
theorem evenShiftOp_apply_of_mem (f : EvenHInftySubspace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    evenShiftOp f z = f (((z ^ 2 - 1 / 4) / 2) ^ (1 / 2 : ℂ)) :=
  evenShiftFun_apply_of_mem f hz

/-- Operator norm bound `‖evenShiftOp‖ ≤ 1`. -/
theorem norm_evenShiftOp_le_one : ‖evenShiftOp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `evenShiftOp` is not a composition operator on `EvenHInftySubspace`: no holomorphic self-map
`φ` of `Metric.ball (0 : ℂ) 1` satisfies `(φ z) ^ 2 = (z ^ 2 - 1 / 4) / 2` near `z = 1 / 2`. -/
theorem not_isCompositionOp_evenShiftOp : ¬ IsCompositionOp evenShiftOp := by
  rintro ⟨φ, ⟨hφ_diff, hφ_maps⟩, hTφ⟩
  let f₂ : EvenHInftySubspace := EvenHInftySubspace.evenMonomial 1
  have hsq_eq : ∀ z ∈ ball (0 : ℂ) 1, (φ z) ^ 2 = (z ^ 2 - 1 / 4) / 2 := by
    intro z hz
    have h := hTφ f₂ z hz
    rw [evenShiftOp_apply_of_mem f₂ hz,
      EvenHInftySubspace.evenMonomial_apply_of_mem 1
        (cpow_half_mem_ball (half_sq_sub_quarter_mem_ball hz)),
      EvenHInftySubspace.evenMonomial_apply_of_mem 1 (hφ_maps hz),
      show 2 * 1 = 2 by rfl, cpow_half_sq] at h
    exact h.symm
  have hz₀ : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hφ_z₀ : φ (1 / 2 : ℂ) = 0 := by
    have h0 := hsq_eq (1 / 2 : ℂ) hz₀
    norm_num at h0
    exact h0
  let Plhs : Polynomial ℂ := Polynomial.X ^ 2
  let Prhs : Polynomial ℂ :=
    Polynomial.C (1 / 2 : ℂ) * (Polynomial.X ^ 2 - Polynomial.C (1 / 4 : ℂ))
  have hdφ := (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz₀)).hasDerivAt
  have hd_lhs := (Plhs.hasDerivAt (φ (1 / 2 : ℂ))).comp (1 / 2 : ℂ) hdφ
  have hd_rhs := Prhs.hasDerivAt (1 / 2 : ℂ)
  have hev : ((fun w : ℂ ↦ Plhs.eval w) ∘ φ) =ᶠ[𝓝 (1 / 2 : ℂ)] (fun z : ℂ ↦ Prhs.eval z) := by
    filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
    simp only [Function.comp_apply, Plhs, Prhs, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, hsq_eq z hz]
    ring
  have hderiv_eq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  rw [hφ_z₀] at hderiv_eq
  simp only [Plhs, Prhs, Polynomial.derivative_pow, Polynomial.derivative_X,
    Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_add] at hderiv_eq
  norm_num at hderiv_eq

/-- Counterexample showing the necessity of `g ≠ 0` in the dual evaluation-preservation criterion:
on the nontrivial Banach space `EvenHInftySubspace` (containing all even monomials `z ^ (2 * n)`),
all point evaluations on `Metric.ball (0 : ℂ) 1` are continuous, the un-repaired condition (ii)
without `g ≠ 0` holds (`g = 0`, `ψ = id`), and `evenShiftOp` maps every interior point-evaluation
functional `K_x` (`x ∈ Metric.ball (0 : ℂ) 1`, with exceptional set `S = ∅`) to an interior
point-evaluation functional `K_w`, yet `evenShiftOp` is not a composition operator. -/
theorem exists_counterexample_aconjugcompop_zero_g :
    (∀ n : ℕ, ∃ f : EvenHInftySubspace, ∀ z ∈ ball (0 : ℂ) 1, f z = z ^ (2 * n)) ∧
    (∃ heval : ∀ z ∈ ball (0 : ℂ) 1, Continuous (fun f : EvenHInftySubspace ↦ f z),
      (∃ (g ψg : EvenHInftySubspace) (ψ : ℂ → ℂ),
        DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) ∧ Set.InjOn ψ (ball (0 : ℂ) 1) ∧
          ∀ z ∈ ball (0 : ℂ) 1, ψg z = ψ z * g z) ∧
      (∃ S : Set ℂ, S ⊆ ball (0 : ℂ) 1 ∧ S.Countable ∧
        (∀ z ∈ ball (0 : ℂ) 1, ¬ AccPt z (𝓟 S)) ∧
        ∀ x : ℂ, (hx : x ∈ ball (0 : ℂ) 1) → x ∉ S →
          ∃ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1),
            (diskEvalCLM heval x hx).comp evenShiftOp = diskEvalCLM heval w hw) ∧
      ¬ IsCompositionOp evenShiftOp) := by
  refine ⟨fun n ↦ ⟨EvenHInftySubspace.evenMonomial n,
      fun _ hz ↦ EvenHInftySubspace.evenMonomial_apply_of_mem n hz⟩,
    fun _ hz ↦ EvenHInftySubspace.continuous_eval hz, ?_, ?_, not_isCompositionOp_evenShiftOp⟩
  · refine ⟨0, 0, id, differentiableOn_id, Function.injective_id.injOn, fun z hz ↦ ?_⟩
    simp [IsAnalyticDiskSpace.zero_apply_of_mem hz]
  · refine ⟨∅, empty_subset _, countable_empty, fun z _ ↦ not_accPt_empty z, fun x hx _ ↦ ?_⟩
    exact ⟨((x ^ 2 - 1 / 4) / 2) ^ (1 / 2 : ℂ),
      cpow_half_mem_ball (half_sq_sub_quarter_mem_ball hx),
      ContinuousLinearMap.ext fun f ↦ evenShiftOp_apply_of_mem f hx⟩

end EvenHInftyCounterexample

/-! ### 3. Multiplier Subspaces $\psi \mathcal{A}$, Algebraic Consistency, and Rigidity -/

section MultiplierSubspaceTheory

/-- The normed subspace $\psi \mathcal{A} \subseteq \mathcal{A}$ of an analytic disc space
$\mathcal{A}$ associated to a multiplier $\psi : \mathbb{C} \to \mathbb{C}$ mapping $\mathcal{A}$
into itself on `Metric.ball (0 : ℂ) 1`, equipped with the norm inherited from $\mathcal{A}$. -/
structure MultiplierSubspace (A : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FunLike A ℂ ℂ] [IsAnalyticDiskSpace A] {ψ : ℂ → ℂ}
    (hψ : ∀ f : A, ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z) where
  /-- Underlying element in the ambient analytic disc space `A`. -/
  val : A
  /-- Witness that `val` belongs to the range of `mulLinearMap hψ`. -/
  mem_range' : val ∈ LinearMap.range (mulLinearMap hψ)

namespace MultiplierSubspace

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [FunLike A ℂ ℂ]
  [IsAnalyticDiskSpace A] {ψ : ℂ → ℂ}
  {hψ : ∀ f : A, ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z}

/-- Function-like coercion evaluating `u : MultiplierSubspace A hψ` via `u.val`. -/
instance instFunLike : FunLike (MultiplierSubspace A hψ) ℂ ℂ where
  coe u := u.val
  coe_injective u v h := by cases u; cases v; congr; exact DFunLike.coe_injective h

/-- Definitional unfolding of function application on `MultiplierSubspace A hψ`. -/
theorem coe_def (u : MultiplierSubspace A hψ) (z : ℂ) : u z = u.val z := rfl

/-- Extensionality via `val` equality on `MultiplierSubspace A hψ`. -/
theorem ext_val {u v : MultiplierSubspace A hψ} (h : u.val = v.val) : u = v := by
  cases u; cases v; congr

/-- Extensionality on `Metric.ball (0 : ℂ) 1` for `MultiplierSubspace A hψ`. -/
theorem ext_on_ball {u v : MultiplierSubspace A hψ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, u z = v z) : u = v :=
  ext_val (IsAnalyticDiskSpace.ext_ball h)

/-- Zero element of `MultiplierSubspace A hψ`. -/
instance instZero : Zero (MultiplierSubspace A hψ) :=
  ⟨⟨0, (LinearMap.range (mulLinearMap hψ)).zero_mem⟩⟩

/-- Addition on `MultiplierSubspace A hψ`. -/
instance instAdd : Add (MultiplierSubspace A hψ) :=
  ⟨fun u v ↦ ⟨u.val + v.val, (LinearMap.range (mulLinearMap hψ)).add_mem u.2 v.2⟩⟩

/-- Negation on `MultiplierSubspace A hψ`. -/
instance instNeg : Neg (MultiplierSubspace A hψ) :=
  ⟨fun u ↦ ⟨-u.val, (LinearMap.range (mulLinearMap hψ)).neg_mem u.2⟩⟩

/-- Subtraction on `MultiplierSubspace A hψ`. -/
instance instSub : Sub (MultiplierSubspace A hψ) :=
  ⟨fun u v ↦ ⟨u.val - v.val, (LinearMap.range (mulLinearMap hψ)).sub_mem u.2 v.2⟩⟩

/-- Complex scalar multiplication on `MultiplierSubspace A hψ`. -/
instance instSMulComplex : SMul ℂ (MultiplierSubspace A hψ) :=
  ⟨fun c u ↦ ⟨c • u.val, (LinearMap.range (mulLinearMap hψ)).smul_mem c u.2⟩⟩

/-- Additive commutative group structure on `MultiplierSubspace A hψ`. -/
instance instAddCommGroup : AddCommGroup (MultiplierSubspace A hψ) where
  add_assoc _ _ _ := ext_val (add_assoc _ _ _)
  zero_add _ := ext_val (zero_add _)
  add_zero _ := ext_val (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext_val (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext_val (sub_eq_add_neg _ _)
  add_comm _ _ := ext_val (add_comm _ _)

/-- Normed additive commutative group structure on `MultiplierSubspace A hψ` inherited
isometrically from `A`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (MultiplierSubspace A hψ) where
  toAddCommGroup := instAddCommGroup
  norm u := ‖u.val‖
  dist u v := dist u.val v.val
  dist_self u := dist_self u.val
  dist_comm u v := dist_comm u.val v.val
  dist_triangle u v w := dist_triangle u.val v.val w.val
  eq_of_dist_eq_zero h := ext_val (eq_of_dist_eq_zero h)
  dist_eq u v := by
    change dist u.val v.val = ‖-u.val + v.val‖
    rw [dist_comm, dist_eq_norm, sub_eq_neg_add, add_comm]

/-- Complex normed vector space structure on `MultiplierSubspace A hψ`. -/
instance instNormedSpaceComplex : NormedSpace ℂ (MultiplierSubspace A hψ) where
  one_smul _ := ext_val (one_smul _ _)
  mul_smul _ _ _ := ext_val (mul_smul _ _ _)
  smul_zero _ := ext_val (smul_zero _)
  smul_add _ _ _ := ext_val (smul_add _ _ _)
  add_smul _ _ _ := ext_val (add_smul _ _ _)
  zero_smul _ := ext_val (zero_smul ℂ _)
  norm_smul_le c u := norm_smul_le c u.val

@[simp, grind =] theorem val_zero : (0 : MultiplierSubspace A hψ).val = 0 := rfl
@[simp, grind =] theorem val_add (u v : MultiplierSubspace A hψ) :
    (u + v).val = u.val + v.val := rfl
@[simp, grind =] theorem val_sub (u v : MultiplierSubspace A hψ) :
    (u - v).val = u.val - v.val := rfl
@[simp, grind =] theorem val_smul (c : ℂ) (u : MultiplierSubspace A hψ) :
    (c • u).val = c • u.val := rfl
@[simp, grind =] theorem norm_val (u : MultiplierSubspace A hψ) : ‖u.val‖ = ‖u‖ := rfl

/-- `MultiplierSubspace A hψ` is a normed space of analytic functions on the open unit disc. -/
instance instIsAnalyticDiskSpace : IsAnalyticDiskSpace (MultiplierSubspace A hψ) where
  differentiableOn u := IsAnalyticDiskSpace.differentiableOn u.val
  ext_ball := ext_on_ball
  add_apply_of_mem u v _ hz := IsAnalyticDiskSpace.add_apply_of_mem u.val v.val hz
  smul_apply_of_mem c u _ hz := IsAnalyticDiskSpace.smul_apply_of_mem c u.val hz

/-- Isometric continuous linear inclusion `MultiplierSubspace A hψ →L[ℂ] A`. -/
@[expose] def valCLM (hψ : ∀ f : A, ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z) :
    MultiplierSubspace A hψ →L[ℂ] A :=
  LinearMap.mkContinuous
    { toFun := val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun u ↦ by simp)

@[simp, grind =]
theorem valCLM_apply (hψ : ∀ f : A, ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z)
    (u : MultiplierSubspace A hψ) : valCLM hψ u = u.val := rfl

/-- Canonical element `ψ * f` in `MultiplierSubspace A hψ` associated to `f : A`. -/
@[expose] def mkMul (hψ : ∀ f : A, ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z) (f : A) :
    MultiplierSubspace A hψ :=
  ⟨mulLinearMap hψ f, ⟨f, rfl⟩⟩

@[simp, grind =]
theorem val_mkMul (hψ : ∀ f : A, ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z) (f : A) :
    (mkMul hψ f).val = mulLinearMap hψ f := rfl

@[simp, grind =]
theorem mkMul_apply_of_mem (hψ : ∀ f : A, ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z)
    (f : A) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkMul hψ f z = ψ z * f z :=
  mulLinearMap_apply_of_mem hψ f hz

/-- Every element of `MultiplierSubspace A hψ` is of the form `mkMul hψ f` for some `f : A`. -/
theorem exists_mkMul_eq (u : MultiplierSubspace A hψ) :
    ∃ f : A, mkMul hψ f = u := by
  rcases u.mem_range' with ⟨f, hf⟩
  exact ⟨f, ext_val hf⟩

/-- When `A` is a Banach space with continuous point evaluations, `f ↦ mkMul hψ f` is a bounded
surjective linear operator `A →L[ℂ] MultiplierSubspace A hψ`. -/
@[expose] def mkMulCLM [CompleteSpace A]
    (heval : ∀ z ∈ ball (0 : ℂ) 1, Continuous (fun f : A ↦ f z))
    (hψ : ∀ f : A, ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z) :
    A →L[ℂ] MultiplierSubspace A hψ :=
  LinearMap.mkContinuous
    { toFun := mkMul hψ
      map_add' := fun f₁ f₂ ↦ ext_val (map_add (mulLinearMap hψ) f₁ f₂)
      map_smul' := fun c f ↦ ext_val (map_smul (mulLinearMap hψ) c f) }
    ‖mulOpCLM heval hψ‖ (fun f ↦ (mulOpCLM heval hψ).le_opNorm f)

@[simp, grind =]
theorem mkMulCLM_apply [CompleteSpace A]
    (heval : ∀ z ∈ ball (0 : ℂ) 1, Continuous (fun f : A ↦ f z))
    (hψ : ∀ f : A, ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z) (f : A) :
    mkMulCLM heval hψ f = mkMul hψ f := rfl

end MultiplierSubspace

/-- If `A` is an algebraically consistent Banach space of analytic functions on
`Metric.ball (0 : ℂ) 1` in which complex polynomials belong to `A`, are dense in `A`, and multiply
`A` into itself, then for every multiplier `ψ` mapping `A` into itself on `Metric.ball (0 : ℂ) 1`,
the normed subspace `MultiplierSubspace A hψ` is algebraically consistent. -/
theorem isAlgebraicallyConsistent_multiplierSubspace
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    [FunLike A ℂ ℂ] [IsAnalyticDiskSpace A]
    (hAC : IsAlgebraicallyConsistent A)
    (hpoly_mem : ∀ P : Polynomial ℂ, ∃ f : A, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z)
    (hpoly_dense : Dense {f : A | ∃ P : Polynomial ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z})
    (hpoly_mult : ∀ (P : Polynomial ℂ) (f : A),
      ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = P.eval z * f z)
    {ψ : ℂ → ℂ} (hψ : ∀ f : A, ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z) :
    IsAlgebraicallyConsistent (MultiplierSubspace A hψ) := by
  have heval : ∀ z ∈ ball (0 : ℂ) 1, Continuous (fun f : A ↦ f z) := hAC.1
  have heval_sub : ∀ z ∈ ball (0 : ℂ) 1,
      Continuous (fun u : MultiplierSubspace A hψ ↦ u z) :=
    fun z hz ↦ (heval z hz).comp (MultiplierSubspace.valCLM hψ).continuous
  refine ⟨heval_sub, fun k hk0 hkm ↦ ?_⟩
  let Mψ : A →L[ℂ] MultiplierSubspace A hψ := MultiplierSubspace.mkMulCLM heval hψ
  have hex_poly : ∃ (P : Polynomial ℂ) (pA : A),
      (∀ z ∈ ball (0 : ℂ) 1, pA z = P.eval z) ∧ k (Mψ pA) ≠ 0 := by
    by_contra! hall
    have hzero_on_A : ∀ f : A, (k.comp Mψ) f = 0 := by
      have hclosed : IsClosed {f : A | (k.comp Mψ) f = 0} :=
        isClosed_eq (k.comp Mψ).continuous continuous_const
      have hsub : {f : A | ∃ P : Polynomial ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z} ⊆
          {f : A | (k.comp Mψ) f = 0} := fun f ⟨P, hfP⟩ ↦ hall P f hfP
      exact fun f ↦ closure_minimal hsub hclosed (hpoly_dense f)
    apply hk0
    ext u
    obtain ⟨f, rfl⟩ := MultiplierSubspace.exists_mkMul_eq u
    exact hzero_on_A f
  rcases hex_poly with ⟨P, pA, hpA, hkp⟩
  let up : MultiplierSubspace A hψ := Mψ pA
  let MP : A →L[ℂ] A := mulOpCLM heval (hpoly_mult P)
  let MψP : A →L[ℂ] MultiplierSubspace A hψ := Mψ.comp MP
  let ktilde : A →L[ℂ] ℂ := (k up)⁻¹ • (k.comp MψP)
  have hktilde_apply : ∀ f : A, ktilde f = (k up)⁻¹ * k (MψP f) := fun f ↦ by simp [ktilde]
  have hMψP_apply : ∀ (f : A) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      MψP f z = ψ z * (P.eval z * f z) := fun f {z} hz ↦ by
    change Mψ (MP f) z = ψ z * (P.eval z * f z)
    rw [MultiplierSubspace.mkMulCLM_apply, MultiplierSubspace.mkMul_apply_of_mem hψ _ hz,
      mulOpCLM_apply_of_mem heval (hpoly_mult P) f hz]
  have hup_apply : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → up z = ψ z * P.eval z := fun {z} hz ↦ by
    change MultiplierSubspace.mkMul hψ pA z = ψ z * P.eval z
    rw [MultiplierSubspace.mkMul_apply_of_mem hψ pA hz, hpA z hz]
  have hktilde_ext : ∀ u : MultiplierSubspace A hψ, ktilde u.val = k u := by
    intro u
    obtain ⟨f, rfl⟩ := MultiplierSubspace.exists_mkMul_eq u
    have hprod : ∀ z ∈ ball (0 : ℂ) 1, MψP (MultiplierSubspace.mkMul hψ f).val z =
        up z * MultiplierSubspace.mkMul hψ f z := fun z hz ↦ by
      rw [hMψP_apply _ hz, MultiplierSubspace.val_mkMul, mulLinearMap_apply_of_mem hψ f hz,
        MultiplierSubspace.mkMul_apply_of_mem hψ f hz, hup_apply hz]
      ring
    rw [hktilde_apply, hkm up (MultiplierSubspace.mkMul hψ f)
      (MψP (MultiplierSubspace.mkMul hψ f).val) hprod, inv_mul_cancel_left₀ hkp]
  have hktilde0 : ktilde ≠ 0 := by
    obtain ⟨one, hone⟩ := hpoly_mem 1
    have hMP_one : MP one = pA := IsAnalyticDiskSpace.ext_ball fun z hz ↦ by
      rw [mulOpCLM_apply_of_mem heval (hpoly_mult P) one hz, hone z hz, Polynomial.eval_one,
        mul_one, hpA z hz]
    have hval1 : ktilde one = 1 := by
      rw [hktilde_apply]
      change (k up)⁻¹ * k (Mψ (MP one)) = 1
      rw [hMP_one]
      exact inv_mul_cancel₀ hkp
    intro h0
    rw [h0, zero_apply] at hval1
    exact zero_ne_one hval1
  have hktilde_mult : IsAlmostMultiplicativeFunctional ktilde := by
    intro f g fg hfg
    let wprod : MultiplierSubspace A hψ := Mψ (MP (MP (mulOpCLM heval hψ fg)))
    have hw_lhs : ∀ z ∈ ball (0 : ℂ) 1, wprod z = MψP fg z * up z := fun z hz ↦ by
      change MultiplierSubspace.mkMul hψ (MP (MP (mulOpCLM heval hψ fg))) z = MψP fg z * up z
      rw [MultiplierSubspace.mkMul_apply_of_mem hψ _ hz,
        mulOpCLM_apply_of_mem heval (hpoly_mult P) _ hz,
        mulOpCLM_apply_of_mem heval (hpoly_mult P) _ hz,
        mulOpCLM_apply_of_mem heval hψ fg hz, hMψP_apply fg hz, hup_apply hz]
      ring
    have hw_rhs : ∀ z ∈ ball (0 : ℂ) 1, wprod z = MψP f z * MψP g z := fun z hz ↦ by
      change MultiplierSubspace.mkMul hψ (MP (MP (mulOpCLM heval hψ fg))) z = MψP f z * MψP g z
      rw [MultiplierSubspace.mkMul_apply_of_mem hψ _ hz,
        mulOpCLM_apply_of_mem heval (hpoly_mult P) _ hz,
        mulOpCLM_apply_of_mem heval (hpoly_mult P) _ hz,
        mulOpCLM_apply_of_mem heval hψ fg hz, hfg z hz, hMψP_apply f hz, hMψP_apply g hz]
      ring
    have heq_k : k (MψP fg) * k up = k (MψP f) * k (MψP g) :=
      (hkm (MψP fg) up wprod hw_lhs).symm.trans (hkm (MψP f) (MψP g) wprod hw_rhs)
    rw [hktilde_apply fg, hktilde_apply f, hktilde_apply g]
    calc (k up)⁻¹ * k (MψP fg)
        = (k up)⁻¹ * (k (MψP fg) * k up) * (k up)⁻¹ := by field_simp [hkp]
      _ = (k up)⁻¹ * (k (MψP f) * k (MψP g)) * (k up)⁻¹ := by rw [heq_k]
      _ = ((k up)⁻¹ * k (MψP f)) * ((k up)⁻¹ * k (MψP g)) := by ring
  obtain ⟨w, hw_ball, hw_eq⟩ := hAC.2 ktilde hktilde0 hktilde_mult
  exact ⟨w, hw_ball, fun u ↦ (hktilde_ext u).symm.trans (hw_eq u.val)⟩

/-- On any multiplier subspace `MultiplierSubspace A hψ` of an algebraically consistent Banach
analytic disc space `A` in which polynomials belong to `A`, are dense in `A`, and multiply `A` into
itself, a nonzero continuous linear operator is almost multiplicative if and only if it is a
composition operator. -/
theorem isAlmostMultiplicative_iff_isCompositionOp_multiplierSubspace
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    [FunLike A ℂ ℂ] [IsAnalyticDiskSpace A]
    (hAC : IsAlgebraicallyConsistent A)
    (hpoly_mem : ∀ P : Polynomial ℂ, ∃ f : A, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z)
    (hpoly_dense : Dense {f : A | ∃ P : Polynomial ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z})
    (hpoly_mult : ∀ (P : Polynomial ℂ) (f : A),
      ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = P.eval z * f z)
    {ψ : ℂ → ℂ} (hψ : ∀ f : A, ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z)
    {T : MultiplierSubspace A hψ →L[ℂ] MultiplierSubspace A hψ} (hT : T ≠ 0) :
    IsAlmostMultiplicative T ↔ IsCompositionOp T := by
  refine ⟨fun hTm ↦ ?_, IsCompositionOp.isAlmostMultiplicative⟩
  have hAC_sub : IsAlgebraicallyConsistent (MultiplierSubspace A hψ) :=
    isAlgebraicallyConsistent_multiplierSubspace hAC hpoly_mem hpoly_dense hpoly_mult hψ
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : MultiplierSubspace A hψ, T u₀ ≠ 0 := by
    by_contra! hall
    exact hT (ContinuousLinearMap.ext hall)
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hu₀ (by simp [h0])
  obtain ⟨f₀, rfl⟩ := MultiplierSubspace.exists_mkMul_eq u₀
  obtain ⟨zf₀, hzf₀⟩ := hpoly_mult Polynomial.X f₀
  let zu₀ : MultiplierSubspace A hψ := MultiplierSubspace.mkMul hψ zf₀
  have huniv : ∃ (g ψg : MultiplierSubspace A hψ) (ψ_u : ℂ → ℂ),
      g ≠ 0 ∧ DifferentiableOn ℂ ψ_u (ball (0 : ℂ) 1) ∧ Set.InjOn ψ_u (ball (0 : ℂ) 1) ∧
        ∀ z ∈ ball (0 : ℂ) 1, ψg z = ψ_u z * g z := by
    refine ⟨MultiplierSubspace.mkMul hψ f₀, zu₀, id, hu₀_ne, differentiableOn_id,
      Function.injective_id.injOn, fun z hz ↦ ?_⟩
    rw [MultiplierSubspace.mkMul_apply_of_mem hψ zf₀ hz, hzf₀ z hz, Polynomial.eval_X,
      MultiplierSubspace.mkMul_apply_of_mem hψ f₀ hz, id_eq]
    ring
  have hTu₀_not_zero : ¬ ∀ z ∈ ball (0 : ℂ) 1, T (MultiplierSubspace.mkMul hψ f₀) z = 0 :=
    fun hall ↦ hu₀ (IsAnalyticDiskSpace.ext_ball fun z hz ↦
      (hall z hz).trans (IsAnalyticDiskSpace.zero_apply_of_mem hz).symm)
  let S : Set ℂ := {x ∈ ball (0 : ℂ) 1 | T (MultiplierSubspace.mkMul hψ f₀) x = 0}
  have hS_sub : S ⊆ ball (0 : ℂ) 1 := fun _ hx ↦ hx.1
  have hS_acc : ∀ z ∈ ball (0 : ℂ) 1, ¬ AccPt z (𝓟 S) :=
    not_accPt_zeroSet_of_differentiableOn
      (IsAnalyticDiskSpace.differentiableOn (T (MultiplierSubspace.mkMul hψ f₀))) hTu₀_not_zero
  have hS_cnt : S.Countable := countable_of_subset_ball_of_not_accPt hS_sub hS_acc
  refine (isCompositionOp_iff_dual_maps_eval_outside_countable hAC_sub.1 huniv T).mpr
    ⟨S, hS_sub, hS_cnt, hS_acc, fun x hx hx_notS ↦ ?_⟩
  let kx : MultiplierSubspace A hψ →L[ℂ] ℂ := (diskEvalCLM hAC_sub.1 x hx).comp T
  have hkx0 : kx ≠ 0 := fun h0 ↦
    hx_notS ⟨hx, by simpa [kx] using DFunLike.congr_fun h0 (MultiplierSubspace.mkMul hψ f₀)⟩
  obtain ⟨w, hw, hw_eq⟩ := hAC_sub.2 kx hkx0 (hTm.comp_eval hx (fun _ ↦ rfl))
  exact ⟨w, hw, ContinuousLinearMap.ext hw_eq⟩

/-- Point-separation failure on `MultiplierSubspace A hψ` when `ψ` has two distinct zeros in
`Metric.ball (0 : ℂ) 1`: every function `u : MultiplierSubspace A hψ` vanishes at both `x` and `y`
(so `MultiplierSubspace A hψ` does not separate points of `Metric.ball (0 : ℂ) 1` in the sense of
Cowen–MacCluer functional Banach spaces). -/
theorem not_separatesPoints_multiplierSubspace_of_two_zeros
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [FunLike A ℂ ℂ] [IsAnalyticDiskSpace A]
    {ψ : ℂ → ℂ} (hψ : ∀ f : A, ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z)
    {x y : ℂ} (hx : x ∈ ball (0 : ℂ) 1) (hy : y ∈ ball (0 : ℂ) 1) (hxy : x ≠ y)
    (hψx : ψ x = 0) (hψy : ψ y = 0) :
    (∀ u : MultiplierSubspace A hψ, u x = 0 ∧ u y = 0) ∧
      ∃ x' ∈ ball (0 : ℂ) 1, ∃ y' ∈ ball (0 : ℂ) 1, x' ≠ y' ∧
        ∀ u : MultiplierSubspace A hψ, u x' = u y' := by
  have hvan : ∀ u : MultiplierSubspace A hψ, u x = 0 ∧ u y = 0 := fun u ↦ by
    obtain ⟨f, rfl⟩ := MultiplierSubspace.exists_mkMul_eq u
    rw [MultiplierSubspace.mkMul_apply_of_mem hψ f hx,
      MultiplierSubspace.mkMul_apply_of_mem hψ f hy, hψx, hψy, zero_mul, zero_mul]
    exact ⟨rfl, rfl⟩
  exact ⟨hvan, x, hx, y, hy, hxy, fun u ↦ (hvan u).1.trans (hvan u).2.symm⟩

end MultiplierSubspaceTheory

/-! ### 4. Concrete Instantiations on $\mathcal{B}_0$, $B_p$, and $A_\alpha^p$ -/

section ClassicalMultiplierInstantiations

private lemma dense_polynomialSubspace_littleBloch :
    Dense {f : LittleBlochSpace | ∃ P : Polynomial ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z} := by
  refine dense_range_ofPolynomial_littleBloch.mono ?_
  rintro _ ⟨P, rfl⟩
  exact ⟨P, fun _ hz ↦ LittleBlochSpace.ofPolynomial_apply_of_mem P hz⟩

private lemma dense_polynomialSubspace_weightedBergman (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)] :
    Dense {f : Complex.DiskWeightedBergmanSpace p α |
      ∃ P : Polynomial ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z} := by
  refine (dense_range_ofPolynomialWeightedBergman p α).mono ?_
  rintro _ ⟨P, rfl⟩
  exact ⟨P, fun _ hz ↦ ofPolynomialWeightedBergman_apply_of_mem P hz⟩

/-- On any multiplier subspace `MultiplierSubspace LittleBlochSpace hψ` of the little Bloch space
$\mathcal{B}_0$, a nonzero continuous linear operator is almost multiplicative if and only if it is
a composition operator. -/
theorem isAlmostMultiplicative_iff_isCompositionOp_multiplier_littleBloch
    {ψ : ℂ → ℂ}
    (hψ : ∀ f : LittleBlochSpace, ∃ g : LittleBlochSpace,
      ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z)
    {T : MultiplierSubspace LittleBlochSpace hψ →L[ℂ] MultiplierSubspace LittleBlochSpace hψ}
    (hT : T ≠ 0) :
    IsAlmostMultiplicative T ↔ IsCompositionOp T :=
  isAlmostMultiplicative_iff_isCompositionOp_multiplierSubspace
    isAlgebraicallyConsistent_littleBlochSpace
    (fun P ↦ ⟨LittleBlochSpace.ofPolynomial P,
      fun _ hz ↦ LittleBlochSpace.ofPolynomial_apply_of_mem P hz⟩)
    dense_polynomialSubspace_littleBloch exists_littleBloch_eq_eval_poly_mul hψ hT

/-- For $1 < p < \infty$, on any multiplier subspace `MultiplierSubspace (AnalyticBesovSpace p) hψ`
of the analytic Besov space $B_p$, a nonzero continuous linear operator is almost multiplicative if
and only if it is a composition operator. -/
theorem isAlmostMultiplicative_iff_isCompositionOp_multiplier_analyticBesov
    {p : ℝ} [Fact (1 < p)] {ψ : ℂ → ℂ}
    (hψ : ∀ f : AnalyticBesovSpace p, ∃ g : AnalyticBesovSpace p,
      ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z)
    {T : MultiplierSubspace (AnalyticBesovSpace p) hψ →L[ℂ]
        MultiplierSubspace (AnalyticBesovSpace p) hψ}
    (hT : T ≠ 0) :
    IsAlmostMultiplicative T ↔ IsCompositionOp T :=
  isAlmostMultiplicative_iff_isCompositionOp_multiplierSubspace
    (isAlgebraicallyConsistent_analyticBesovSpace p)
    (fun P ↦ ⟨AnalyticBesovSpace.ofPolynomial p P,
      fun _ hz ↦ AnalyticBesovSpace.ofPolynomial_apply_of_mem P hz⟩)
    AnalyticBesovSpace.dense_polynomialSubspace
    AnalyticBesovSpace.exists_mul_polynomial_besov hψ hT

/-- For $1 \le p < \infty$ and $\alpha > -1$, on any multiplier subspace
`MultiplierSubspace (Complex.DiskWeightedBergmanSpace p α) hψ` of the weighted Bergman space
$A_\alpha^p$, a nonzero continuous linear operator is almost multiplicative if and only if it is a
composition operator. -/
theorem isAlmostMultiplicative_iff_isCompositionOp_multiplier_weightedBergman
    {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)] {ψ : ℂ → ℂ}
    (hψ : ∀ f : Complex.DiskWeightedBergmanSpace p α,
      ∃ g : Complex.DiskWeightedBergmanSpace p α, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z)
    {T : MultiplierSubspace (Complex.DiskWeightedBergmanSpace p α) hψ →L[ℂ]
        MultiplierSubspace (Complex.DiskWeightedBergmanSpace p α) hψ}
    (hT : T ≠ 0) :
    IsAlmostMultiplicative T ↔ IsCompositionOp T :=
  isAlmostMultiplicative_iff_isCompositionOp_multiplierSubspace
    (isAlgebraicallyConsistent_diskWeightedBergmanSpace p α)
    (fun P ↦ ⟨ofPolynomialWeightedBergman p α P,
      fun _ hz ↦ ofPolynomialWeightedBergman_apply_of_mem P hz⟩)
    (dense_polynomialSubspace_weightedBergman p α)
    exists_mul_polynomial_weightedBergman hψ hT

/-- Explicit polynomial multiplier `ψ(z) = z ^ 2 - 1 / 4` having two distinct zeros `1 / 2` and
`-1 / 2` inside `Metric.ball (0 : ℂ) 1`. -/
def twoZeroSymbol (z : ℂ) : ℂ := z ^ 2 - 1 / 4

private lemma remark_cowen_twoZeroSymbol_of_axioms
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    [FunLike A ℂ ℂ] [IsAnalyticDiskSpace A]
    (hAC : IsAlgebraicallyConsistent A)
    (hpoly_mem : ∀ P : Polynomial ℂ, ∃ f : A, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z)
    (hpoly_dense : Dense {f : A | ∃ P : Polynomial ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z})
    (hpoly_mult : ∀ (P : Polynomial ℂ) (f : A),
      ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = P.eval z * f z) :
    ∃ hψ : ∀ f : A, ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = twoZeroSymbol z * f z,
      Nontrivial (MultiplierSubspace A hψ) ∧
      IsAlgebraicallyConsistent (MultiplierSubspace A hψ) ∧
      (∃ x ∈ ball (0 : ℂ) 1, ∃ y ∈ ball (0 : ℂ) 1, x ≠ y ∧
        ∀ u : MultiplierSubspace A hψ, u x = 0 ∧ u y = 0) ∧
      ∀ T : MultiplierSubspace A hψ →L[ℂ] MultiplierSubspace A hψ,
        T ≠ 0 → (IsAlmostMultiplicative T ↔ IsCompositionOp T) := by
  have hψ : ∀ f : A, ∃ g : A, ∀ z ∈ ball (0 : ℂ) 1, g z = twoZeroSymbol z * f z := fun f ↦ by
    obtain ⟨g, hg⟩ := hpoly_mult (Polynomial.X ^ 2 - Polynomial.C (1 / 4 : ℂ)) f
    exact ⟨g, fun z hz ↦ (hg z hz).trans (by simp [twoZeroSymbol])⟩
  obtain ⟨one, hone⟩ := hpoly_mem 1
  have hnt : Nontrivial (MultiplierSubspace A hψ) :=
    ⟨⟨MultiplierSubspace.mkMul hψ one, 0, fun h ↦ by
      have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
      have hev := DFunLike.congr_fun h 0
      rw [MultiplierSubspace.mkMul_apply_of_mem hψ one h0, hone 0 h0, Polynomial.eval_one,
        IsAnalyticDiskSpace.zero_apply_of_mem h0] at hev
      norm_num [twoZeroSymbol] at hev⟩⟩
  have hx : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hy : (-1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hsep := (not_separatesPoints_multiplierSubspace_of_two_zeros hψ hx hy
    (by norm_num) (by norm_num [twoZeroSymbol]) (by norm_num [twoZeroSymbol])).1
  exact ⟨hψ, hnt,
    isAlgebraicallyConsistent_multiplierSubspace hAC hpoly_mem hpoly_dense hpoly_mult hψ,
    ⟨1 / 2, hx, -1 / 2, hy, by norm_num, hsep⟩,
    fun _ hT ↦ isAlmostMultiplicative_iff_isCompositionOp_multiplierSubspace
      hAC hpoly_mem hpoly_dense hpoly_mult hψ hT⟩

/-- Concrete instantiation on `LittleBlochSpace` ($\mathcal{B}_0$) with `twoZeroSymbol`:
`(z ^ 2 - 1 / 4) \mathcal{B}_0` is nontrivial, fails Cowen–MacCluer point separation at
`1 / 2 ≠ -1 / 2` in `Metric.ball (0 : ℂ) 1`, is algebraically consistent, and satisfies
composition-operator rigidity for every nonzero almost multiplicative operator. -/
theorem remark_cowen_twoZeroSymbol_littleBloch :
    ∃ hψ : ∀ f : LittleBlochSpace, ∃ g : LittleBlochSpace,
        ∀ z ∈ ball (0 : ℂ) 1, g z = twoZeroSymbol z * f z,
      Nontrivial (MultiplierSubspace LittleBlochSpace hψ) ∧
      IsAlgebraicallyConsistent (MultiplierSubspace LittleBlochSpace hψ) ∧
      (∃ x ∈ ball (0 : ℂ) 1, ∃ y ∈ ball (0 : ℂ) 1, x ≠ y ∧
        ∀ u : MultiplierSubspace LittleBlochSpace hψ, u x = 0 ∧ u y = 0) ∧
      ∀ T : MultiplierSubspace LittleBlochSpace hψ →L[ℂ]
          MultiplierSubspace LittleBlochSpace hψ,
        T ≠ 0 → (IsAlmostMultiplicative T ↔ IsCompositionOp T) :=
  remark_cowen_twoZeroSymbol_of_axioms
    isAlgebraicallyConsistent_littleBlochSpace
    (fun P ↦ ⟨LittleBlochSpace.ofPolynomial P,
      fun _ hz ↦ LittleBlochSpace.ofPolynomial_apply_of_mem P hz⟩)
    dense_polynomialSubspace_littleBloch
    exists_littleBloch_eq_eval_poly_mul

/-- Concrete instantiation on `AnalyticBesovSpace p` ($B_p$, $1 < p < \infty$) with `twoZeroSymbol`:
`(z ^ 2 - 1 / 4) B_p` is nontrivial, fails Cowen–MacCluer point separation at `1 / 2 ≠ -1 / 2` in
`Metric.ball (0 : ℂ) 1`, is algebraically consistent, and satisfies composition-operator rigidity
for every nonzero almost multiplicative operator. -/
theorem remark_cowen_twoZeroSymbol_analyticBesov (p : ℝ) [Fact (1 < p)] :
    ∃ hψ : ∀ f : AnalyticBesovSpace p, ∃ g : AnalyticBesovSpace p,
        ∀ z ∈ ball (0 : ℂ) 1, g z = twoZeroSymbol z * f z,
      Nontrivial (MultiplierSubspace (AnalyticBesovSpace p) hψ) ∧
      IsAlgebraicallyConsistent (MultiplierSubspace (AnalyticBesovSpace p) hψ) ∧
      (∃ x ∈ ball (0 : ℂ) 1, ∃ y ∈ ball (0 : ℂ) 1, x ≠ y ∧
        ∀ u : MultiplierSubspace (AnalyticBesovSpace p) hψ, u x = 0 ∧ u y = 0) ∧
      ∀ T : MultiplierSubspace (AnalyticBesovSpace p) hψ →L[ℂ]
          MultiplierSubspace (AnalyticBesovSpace p) hψ,
        T ≠ 0 → (IsAlmostMultiplicative T ↔ IsCompositionOp T) :=
  remark_cowen_twoZeroSymbol_of_axioms
    (isAlgebraicallyConsistent_analyticBesovSpace p)
    (fun P ↦ ⟨AnalyticBesovSpace.ofPolynomial p P,
      fun _ hz ↦ AnalyticBesovSpace.ofPolynomial_apply_of_mem P hz⟩)
    AnalyticBesovSpace.dense_polynomialSubspace
    AnalyticBesovSpace.exists_mul_polynomial_besov

/-- Concrete instantiation on `Complex.DiskWeightedBergmanSpace p α` ($A_\alpha^p$,
$1 \le p < \infty$, $\alpha > -1$) with `twoZeroSymbol`: `(z ^ 2 - 1 / 4) A_\alpha^p` is
nontrivial, fails Cowen–MacCluer point separation at `1 / 2 ≠ -1 / 2` in `Metric.ball (0 : ℂ) 1`,
is algebraically consistent, and satisfies composition-operator rigidity for every nonzero almost
multiplicative operator. -/
theorem remark_cowen_twoZeroSymbol_weightedBergman (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)] :
    ∃ hψ : ∀ f : Complex.DiskWeightedBergmanSpace p α,
        ∃ g : Complex.DiskWeightedBergmanSpace p α,
          ∀ z ∈ ball (0 : ℂ) 1, g z = twoZeroSymbol z * f z,
      Nontrivial (MultiplierSubspace (Complex.DiskWeightedBergmanSpace p α) hψ) ∧
      IsAlgebraicallyConsistent (MultiplierSubspace (Complex.DiskWeightedBergmanSpace p α) hψ) ∧
      (∃ x ∈ ball (0 : ℂ) 1, ∃ y ∈ ball (0 : ℂ) 1, x ≠ y ∧
        ∀ u : MultiplierSubspace (Complex.DiskWeightedBergmanSpace p α) hψ, u x = 0 ∧ u y = 0) ∧
      ∀ T : MultiplierSubspace (Complex.DiskWeightedBergmanSpace p α) hψ →L[ℂ]
          MultiplierSubspace (Complex.DiskWeightedBergmanSpace p α) hψ,
        T ≠ 0 → (IsAlmostMultiplicative T ↔ IsCompositionOp T) :=
  remark_cowen_twoZeroSymbol_of_axioms
    (isAlgebraicallyConsistent_diskWeightedBergmanSpace p α)
    (fun P ↦ ⟨ofPolynomialWeightedBergman p α P,
      fun _ hz ↦ ofPolynomialWeightedBergman_apply_of_mem P hz⟩)
    (dense_polynomialSubspace_weightedBergman p α)
    exists_mul_polynomial_weightedBergman

private lemma dense_polynomialSubspace_hardy (p : ℝ) [Fact (1 ≤ p)] :
    Dense {f : Complex.DiskHardySpace p |
      ∃ P : Polynomial ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z} := by
  refine (denseRange_ofPolynomialHardy p).mono ?_
  rintro _ ⟨P, rfl⟩
  exact ⟨P, fun _ hz ↦ ofPolynomialHardy_apply_of_mem p P hz⟩

/-- For $1 \le p < \infty$, on any multiplier subspace
`MultiplierSubspace (Complex.DiskHardySpace p) hψ` of the Hardy space $H^p(\mathbb{D})$, a nonzero
continuous linear operator is almost multiplicative if and only if it is a composition operator. -/
theorem isAlmostMultiplicative_iff_isCompositionOp_multiplier_hardy
    {p : ℝ} [Fact (1 ≤ p)] {ψ : ℂ → ℂ}
    (hψ : ∀ f : Complex.DiskHardySpace p,
      ∃ g : Complex.DiskHardySpace p, ∀ z ∈ ball (0 : ℂ) 1, g z = ψ z * f z)
    {T : MultiplierSubspace (Complex.DiskHardySpace p) hψ →L[ℂ]
        MultiplierSubspace (Complex.DiskHardySpace p) hψ}
    (hT : T ≠ 0) :
    IsAlmostMultiplicative T ↔ IsCompositionOp T :=
  isAlmostMultiplicative_iff_isCompositionOp_multiplierSubspace
    (isAlgebraicallyConsistent_diskHardySpace p)
    (fun P ↦ ⟨ofPolynomialHardy p P, fun _ hz ↦ ofPolynomialHardy_apply_of_mem p P hz⟩)
    (dense_polynomialSubspace_hardy p)
    (exists_mul_polynomial_hardy p) hψ hT

/-- Concrete instantiation on `Complex.DiskHardySpace p` ($H^p$, $1 \le p < \infty$) with
`twoZeroSymbol`: `(z ^ 2 - 1 / 4) H^p` is nontrivial, fails Cowen–MacCluer point separation at
`1 / 2 ≠ -1 / 2` in `Metric.ball (0 : ℂ) 1`, is algebraically consistent, and satisfies
composition-operator rigidity for every nonzero almost multiplicative operator. -/
theorem remark_cowen_twoZeroSymbol_hardy (p : ℝ) [Fact (1 ≤ p)] :
    ∃ hψ : ∀ f : Complex.DiskHardySpace p,
        ∃ g : Complex.DiskHardySpace p,
          ∀ z ∈ ball (0 : ℂ) 1, g z = twoZeroSymbol z * f z,
      Nontrivial (MultiplierSubspace (Complex.DiskHardySpace p) hψ) ∧
      IsAlgebraicallyConsistent (MultiplierSubspace (Complex.DiskHardySpace p) hψ) ∧
      (∃ x ∈ ball (0 : ℂ) 1, ∃ y ∈ ball (0 : ℂ) 1, x ≠ y ∧
        ∀ u : MultiplierSubspace (Complex.DiskHardySpace p) hψ, u x = 0 ∧ u y = 0) ∧
      ∀ T : MultiplierSubspace (Complex.DiskHardySpace p) hψ →L[ℂ]
          MultiplierSubspace (Complex.DiskHardySpace p) hψ,
        T ≠ 0 → (IsAlmostMultiplicative T ↔ IsCompositionOp T) :=
  remark_cowen_twoZeroSymbol_of_axioms
    (isAlgebraicallyConsistent_diskHardySpace p)
    (fun P ↦ ⟨ofPolynomialHardy p P, fun _ hz ↦ ofPolynomialHardy_apply_of_mem p P hz⟩)
    (dense_polynomialSubspace_hardy p)
    (exists_mul_polynomial_hardy p)

end ClassicalMultiplierInstantiations

end Papers.arxiv_2512_05798
