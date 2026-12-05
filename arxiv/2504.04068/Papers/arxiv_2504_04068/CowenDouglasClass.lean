module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Fricain, Jaydeb Sarkar, "The
   Cowen-Douglas class and de Branges-Rovnyak spaces", arXiv:2504.04068,
   https://arxiv.org/abs/2504.04068v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.DeBrangesRovnyak.Basic
public import PaperLib.Analysis.DeBrangesRovnyak.NonExtremeModel
public import PaperLib.Analysis.DeBrangesRovnyak.NonExtremeShift

/-!
# Cowen–Douglas Class Membership for Shifts on de Branges–Rovnyak Spaces

Formalizes Sections 1 and 2 of Fricain and Sarkar
(`arXiv:2504.04068`), characterizing when the backward shift $X_b = S^*|_{\mathcal{H}(b)}$ and the
adjoint forward shift $S_b^* = (S|_{\mathcal{H}(b)})^*$ on a de Branges–Rovnyak space
$\mathcal{H}(b)$ belong to the Cowen–Douglas class $B_n(\Omega)$ over open subsets of $\mathbb{C}$.

## Main declarations

* `Papers.arxiv_2504_04068.lem_Sb_fredholm`: Fredholmness of $S_b - \omega I$ for non-extreme
  $b \in H^\infty_1$ and $\omega \in \mathbb{D}$, with $\ker(S_b - \omega I) = \{0\}$,
  $\mathrm{ran}(S_b - \omega I) = (\mathbb{C} k_\omega^b)^\perp$,
  $\ker(S_b^* - \overline{\omega} I) = \mathbb{C} k_\omega^b$, and
  $\mathrm{Ind}(S_b - \omega I) = -1$.
* `Papers.arxiv_2504_04068.thm_cd_class_extreme`,
  `Papers.arxiv_2504_04068.thm_cd_class_non_extreme`,
  `Papers.arxiv_2504_04068.thm_cd_class`: dichotomy showing $X_b \notin B_n(\Omega)$ for every
  $n \in \mathbb{N}$ and nonempty open $\Omega \subseteq \mathbb{C}$ when $b \in H^\infty_1$ is
  extreme, whereas $X_b \in B_1(\mathbb{D})$ when $b \in H^\infty_1$ is non-extreme.
* `Papers.arxiv_2504_04068.thm_sb_star_cd`: membership $S_b^* \in B_1(\mathbb{D})$ for every
  non-extreme $b \in H^\infty_1$.

## Source correspondence

In `Version-4-4-25.tex` (`arXiv:2504.04068`):

* `\eqref{eq:adjoint-Xb-nonextreme}`: `adjoint_backwardShift_nonExtreme`.
* `\label{lem-Sb-Fredholm}` (Lemma 2.1): `lem_Sb_fredholm`.
* `\label{thm:CD-class}` (Theorem 1.1): `thm_cd_class_extreme`, `thm_cd_class_non_extreme`,
  `thm_cd_class`.
* `\label{Thm:Sbstar-CD}` (Theorem 2.3): `thm_sb_star_cd`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex ContinuousLinearMap Filter InnerProductSpace Metric Set Submodule Topology
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal

namespace Papers.arxiv_2504_04068

open TauCeti DeBrangesRovnyak DeBrangesRovnyak.DeBrangesRovnyakSpace

abbrev _root_.ContinuousLinearMap.IsCowenDouglas
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (n : ℕ) (Ω : Set ℂ) : Prop :=
  PaperLib.ContinuousLinearMap.IsCowenDouglas n Ω T

section Section2Preliminaries

/-- Reproducing kernel formula
$k_\omega^b(z) = (1 - \overline{b(\omega)} b(z)) / (1 - \bar{\omega} z)$ for
$z, \omega \in \mathbb{D}$ and $b \in H^\infty_1$. -/
theorem reproducingKernel_formula
    (b : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (hb : b ∈ Metric.closedBall 0 1)
    (ω : Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (reproducingKernel b ω).diskFunction z =
      (1 - starRingEnd ℂ (Complex.evalHInftyDisc b ω) * Complex.evalHInftyDisc b z) /
        (1 - starRingEnd ℂ (ω : ℂ) * z) :=
  diskFunction_reproducingKernel hb ω (mem_ball_zero_iff.mp hz)

/-- Reproducing property $f(\omega) = \langle f, k_\omega^b \rangle_b$ for $f \in \mathcal{H}(b)$
and $\omega \in \mathbb{D}$. -/
theorem reproducing_property
    (b : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (ω : Metric.ball (0 : ℂ) 1) (f : DeBrangesRovnyakSpace b) :
    f.diskFunction ω = ⟪reproducingKernel b ω, f⟫_ℂ :=
  (inner_reproducingKernel b ω f).symm

/-- Difference-quotient identity $(z - \omega)(Q_\omega f)(z) = f(z) - f(\omega)$ on $\mathbb{D}$
and specialization $Q_0 = X_b$. -/
theorem diffQuotient_properties
    (b : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (hb : b ∈ Metric.closedBall 0 1) :
    (∀ (ω : Metric.ball (0 : ℂ) 1) (f : DeBrangesRovnyakSpace b) {z : ℂ},
      z ∈ Metric.ball (0 : ℂ) 1 →
        (z - (ω : ℂ)) * (diffQuotient b hb (ω : ℂ) f).diskFunction z =
          f.diskFunction z - f.diskFunction ω) ∧
      diffQuotient b hb 0 = backwardShift b hb :=
  ⟨fun ω f _ hz ↦ mul_sub_diskFunction_diffQuotient b hb ω.2 f hz, diffQuotient_zero b hb⟩

/-- Rank-one adjoint perturbation formula $X_b^* = S_b - b \otimes S^* b$ for non-extreme
$b \in H^\infty_1$ (`\eqref{eq:adjoint-Xb-nonextreme}`). -/
theorem adjoint_backwardShift_nonExtreme
    (b : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (hb : b ∈ Metric.closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (Metric.closedBall 0 1)) :
    (backwardShift b hb)† =
      forwardShift b hb hnon - rankOne ℂ (symbolVec b hb hnon) (shiftedSymbolVec b hb) :=
  adjoint_backwardShift b hb hnon

end Section2Preliminaries

section MainResults

/-- **Lemma 2.1.** Let $b$ be a non-extreme point of $H^\infty_1$ and
let $\omega \in \mathbb{D}$. Then $S_b - \omega I$ is a Fredholm operator on $\mathcal{H}(b)$ with
$\ker(S_b - \omega I) = \{0\}$, $\mathrm{ran}(S_b - \omega I) = (\mathbb{C} k_\omega^b)^\perp$,
$\ker(S_b^* - \overline{\omega} I) = \mathbb{C} k_\omega^b$, and
$\mathrm{Ind}(S_b - \omega I) = -1$. -/
theorem lem_Sb_fredholm
    (b : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (hb : b ∈ Metric.closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (Metric.closedBall 0 1))
    (ω : Metric.ball (0 : ℂ) 1) :
    (forwardShift b hb hnon -
        (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)).IsFredholm ∧
      LinearMap.ker ((forwardShift b hb hnon -
        (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
          DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b) = ⊥ ∧
      LinearMap.range ((forwardShift b hb hnon -
        (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
          DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b) =
        (ℂ ∙ reproducingKernel b ω)ᗮ ∧
      LinearMap.ker (((forwardShift b hb hnon)† -
        starRingEnd ℂ (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
          DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b) =
        ℂ ∙ reproducingKernel b ω ∧
      (forwardShift b hb hnon -
        (ω : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)).index = -1 :=
  ⟨isFredholm_forwardShift_sub_smul b hb hnon ω,
    ker_forwardShift_sub_smul_eq_bot b hb hnon ω,
    range_forwardShift_sub_smul_eq_orthogonal b hb hnon ω,
    ker_adjoint_forwardShift_sub_conj_smul b hb hnon ω,
    index_forwardShift_sub_smul b hb hnon ω⟩

/-- **Theorem 1.1(i).** If $b \in H^\infty_1$ is an extreme point of
$H^\infty_1$, then $X_b \notin B_n(\Omega)$ for every $n \in \mathbb{N}$ and every nonempty open
subset $\Omega \subseteq \mathbb{C}$. -/
theorem thm_cd_class_extreme
    (b : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (hb : b ∈ Metric.closedBall 0 1)
    (hext : b ∈ extremePoints ℝ (Metric.closedBall 0 1))
    (n : ℕ) {Ω : Set ℂ} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ¬ (backwardShift b hb).IsCowenDouglas n Ω :=
  not_isCowenDouglas_backwardShift_of_mem_extremePoints hb hext n hΩ_open hΩ_ne

/-- **Theorem 1.1(ii).** If $b \in H^\infty_1$ is a non-extreme point of
$H^\infty_1$, then $X_b \in B_1(\mathbb{D})$. -/
theorem thm_cd_class_non_extreme
    (b : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (hb : b ∈ Metric.closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (Metric.closedBall 0 1)) :
    (backwardShift b hb).IsCowenDouglas 1 (Metric.ball (0 : ℂ) 1) :=
  isCowenDouglas_backwardShift_of_not_mem_extremePoints b hb hnon

/-- **Theorem 1.1.** For $b \in H^\infty_1$:
(i) if $b$ is an extreme point of $H^\infty_1$, then $X_b \notin B_n(\Omega)$ for every
$n \in \mathbb{N}$ and nonempty open $\Omega \subseteq \mathbb{C}$;
(ii) if $b$ is non-extreme, then $X_b \in B_1(\mathbb{D})$. -/
theorem thm_cd_class
    (b : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (hb : b ∈ Metric.closedBall 0 1) :
    (b ∈ extremePoints ℝ (Metric.closedBall 0 1) →
      ∀ (n : ℕ) {Ω : Set ℂ}, IsOpen Ω → Ω.Nonempty →
        ¬ (backwardShift b hb).IsCowenDouglas n Ω) ∧
    (b ∉ extremePoints ℝ (Metric.closedBall 0 1) →
      (backwardShift b hb).IsCowenDouglas 1 (Metric.ball (0 : ℂ) 1)) :=
  ⟨fun hext n _ hΩ_open hΩ_ne ↦ thm_cd_class_extreme b hb hext n hΩ_open hΩ_ne,
    fun hnon ↦ thm_cd_class_non_extreme b hb hnon⟩

/-- **Theorem 2.3.** Let $b$ be a non-extreme point of $H^\infty_1$.
Then $S_b^* \in B_1(\mathbb{D})$. -/
theorem thm_sb_star_cd
    (b : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (hb : b ∈ Metric.closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (Metric.closedBall 0 1)) :
    ((forwardShift b hb hnon)†).IsCowenDouglas 1 (Metric.ball (0 : ℂ) 1) :=
  isCowenDouglas_adjoint_forwardShift b hb hnon

end MainResults

end Papers.arxiv_2504_04068
