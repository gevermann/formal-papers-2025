module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kabanov, Mikhail A. Sonin, "On the
   entropy minimal martingale measure in the exponential Ornstein-Uhlenbeck stochastic
   volatility model", arXiv:2501.02396, https://arxiv.org/abs/2501.02396. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.Planar.Correlated
public import PaperLib.Probability.StochasticCalculus.Girsanov
public import TauCeti.Probability.BrownianMotion.Filtered

import Papers.arxiv_2501_02396.HobsonComplexMartingale
import PaperLib.Probability.StochasticCalculus.LevyCharacterization.ExponentialMartingale
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.Novikov
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.Martingale.Local.Congruence
import TauCeti.Probability.Martingale.Local.Nonnegative
import TauCeti.Probability.Process.Patching
import TauCeti.Probability.Process.StochasticInterval

/-!
# Two-Factor Hobson Girsanov Density, Supermartingale, and Change of Measure (Section 5)

This module formalizes the two-factor Girsanov density and change-of-measure theorem of Section 5
of Yuri Kabanov and Mikhail A. Sonin, *"On the entropy-minimal martingale measure in the
exponential Ornstein--Uhlenbeck stochastic volatility model"* (`arXiv:2501.02396v1`):

1. **Two-factor Hobson density and measure (`hobsonDensity`, `hobsonMeasure`)**:
   for locally Brownian-integrable predictable processes $\lambda$ and $\xi$ and an orthogonal
   filtered Brownian pair `(B, B_tilde)`, the two-factor Doléans–Dade product
   $Z^\xi_t = \mathcal{E}(-\lambda \bullet B)_t \mathcal{E}(-\xi \bullet \tilde{B})_t$ is
   strictly positive everywhere.
2. **Supermartingale and martingale criterion (`supermartingale_hobsonDensity`,
   `integral_hobsonDensity_le_one`, `martingale_hobsonDensity_min_iff_integral_eq_one`)**:
   $Z^\xi$ is a nonnegative `(ℱ, P)`-supermartingale, and $t \mapsto Z^\xi_{t \wedge T}$ is a
   true `(ℱ, P)`-martingale iff $\mathbb{E}[Z^\xi_T] = 1$.
3. **Two-factor Girsanov theorem (`hobsonMeasure_girsanov_brownian`)**:
   when $\mathbb{E}[Z^\xi_T] = 1$, $Q^\xi = Z^\xi_T \cdot P \sim P$ is a probability measure
   under which $(B^\lambda, \tilde{B}^\xi)$ is an orthogonal filtered Brownian pair
   `IsFilteredCorrelatedBrownian ℱ 0 B^\lambda \tilde{B}^\xi Q^\xi`.

## Main declarations

* `Papers.«arxiv-2501.02396».hobsonDensity`
* `Papers.«arxiv-2501.02396».hobsonMeasure`
* `Papers.«arxiv-2501.02396».supermartingale_hobsonDensity`
* `Papers.«arxiv-2501.02396».integral_hobsonDensity_le_one`
* `Papers.«arxiv-2501.02396».martingale_hobsonDensity_min_iff_integral_eq_one`
* `Papers.«arxiv-2501.02396».hobsonMeasure_girsanov_brownian`

## Source correspondence

* Section 5 (`Sonin_03.01.2025.tex`, lines 360–392): `hobsonDensity`, `hobsonMeasure`,
  `supermartingale_hobsonDensity`, `integral_hobsonDensity_le_one`,
  `martingale_hobsonDensity_min_iff_integral_eq_one`, `hobsonMeasure_girsanov_brownian`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2501_02396

/-! ### 1. Two-Factor Hobson Girsanov Density and Measure (Section 5) -/

/-- The two-factor Hobson Doléans–Dade density process
$Z^\xi_t = \mathcal{E}(-\lambda \bullet B)_t \mathcal{E}(-\xi \bullet \tilde{B})_t$. -/
@[expose] def hobsonDensity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hBtilde : IsFilteredPreBrownianReal ℱ B_tilde P)
    (lam xi : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  hB.stochasticExp (-lam) t ω * hBtilde.stochasticExp (-xi) t ω

/-- Pointwise evaluation of `hobsonDensity`. -/
@[simp, grind =]
theorem hobsonDensity_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hBtilde : IsFilteredPreBrownianReal ℱ B_tilde P)
    (lam xi : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    hobsonDensity hB hBtilde lam xi t ω =
      hB.stochasticExp (-lam) t ω * hBtilde.stochasticExp (-xi) t ω := rfl

/-- Strict positivity $Z^\xi_t(\omega) > 0$ of the two-factor Hobson density. -/
theorem hobsonDensity_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hBtilde : IsFilteredPreBrownianReal ℱ B_tilde P)
    (lam xi : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < hobsonDensity hB hBtilde lam xi t ω :=
  mul_pos (hB.stochasticExp_pos (-lam) t ω) (hBtilde.stochasticExp_pos (-xi) t ω)

/-- Nonnegativity $Z^\xi_t(\omega) \ge 0$ of the two-factor Hobson density. -/
theorem hobsonDensity_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hBtilde : IsFilteredPreBrownianReal ℱ B_tilde P)
    (lam xi : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ hobsonDensity hB hBtilde lam xi t ω :=
  (hobsonDensity_pos hB hBtilde lam xi t ω).le

/-- The two-factor Hobson Girsanov measure $Q^\xi = Z^\xi_T \cdot P$ on `[0, T]`. -/
@[expose] def hobsonMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hBtilde : IsFilteredPreBrownianReal ℱ B_tilde P)
    (lam xi : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : Measure Ω :=
  girsanovMeasure P (hobsonDensity hB hBtilde lam xi) T

/-- Definitional unfolding of `hobsonMeasure`. -/
theorem hobsonMeasure_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hBtilde : IsFilteredPreBrownianReal ℱ B_tilde P)
    (lam xi : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    hobsonMeasure P hB hBtilde lam xi T =
      girsanovMeasure P (hobsonDensity hB hBtilde lam xi) T := rfl

/-- `hobsonMeasure P hB hBtilde lam xi T` is always absolutely continuous with respect to `P`. -/
theorem hobsonMeasure_absolutelyContinuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hBtilde : IsFilteredPreBrownianReal ℱ B_tilde P)
    (lam xi : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    hobsonMeasure P hB hBtilde lam xi T ≪ P :=
  girsanovMeasure_absolutelyContinuous P (hobsonDensity hB hBtilde lam xi) T

/-- Because $Z^\xi_T > 0$ everywhere, `P` is absolutely continuous with respect to `hobsonMeasure`
whenever $Z^\xi_T$ is `P`-a.e. measurable. -/
theorem absolutelyContinuous_hobsonMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hBtilde : IsFilteredPreBrownianReal ℱ B_tilde P)
    {lam xi : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hZ_aem : AEMeasurable (hobsonDensity hB hBtilde lam xi T) P) :
    P ≪ hobsonMeasure P hB hBtilde lam xi T :=
  absolutelyContinuous_girsanovMeasure hZ_aem (.of_forall fun ω ↦ hobsonDensity_pos _ _ _ _ T ω)

private lemma integrable_of_integral_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf : ∫ ω, f ω ∂P = 1) : Integrable f P := by
  by_contra hni; rw [integral_undef hni] at hf; norm_num at hf

/-- `hobsonMeasure P hB hBtilde lam xi T` is a probability measure whenever
$\mathbb{E}[Z^\xi_T] = 1$. -/
theorem isProbabilityMeasure_hobsonMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hBtilde : IsFilteredPreBrownianReal ℱ B_tilde P)
    {lam xi : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hZ_one : ∫ ω, hobsonDensity hB hBtilde lam xi T ω ∂P = 1) :
    IsProbabilityMeasure (hobsonMeasure P hB hBtilde lam xi T) :=
  isProbabilityMeasure_girsanovMeasure (integrable_of_integral_eq_one hZ_one)
    (.of_forall fun ω ↦ hobsonDensity_nonneg _ _ _ _ T ω) hZ_one

private lemma hobsonDensity_zero_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hBt : IsFilteredPreBrownianReal ℱ B_tilde P)
    (hcB : ∀ᵐ ω ∂P, Continuous (B · ω)) (hcBt : ∀ᵐ ω ∂P, Continuous (B_tilde · ω))
    {lam xi : ℝ≥0 → Ω → ℝ} (hlam : LocallyBrownianIntegrable ℱ P lam)
    (hxi : LocallyBrownianIntegrable ℱ P xi) :
    hobsonDensity hB hBt lam xi 0 =ᵐ[P] 1 := by
  filter_upwards [hB.stochasticExp_zero_time_ae_eq hcB hlam.neg,
    hBt.stochasticExp_zero_time_ae_eq hcBt hxi.neg] with ω h1 h2
  have h1' : hB.stochasticExp (-lam) 0 ω = 1 := h1
  have h2' : hBt.stochasticExp (-xi) 0 ω = 1 := h2
  change hB.stochasticExp (-lam) 0 ω * hBt.stochasticExp (-xi) 0 ω = 1
  rw [h1', h2', mul_one]

/-! ### 2. Two-Factor Supermartingale and Girsanov Theorems (Section 5) -/

/-- **Two-factor Hobson density supermartingale**: for any orthogonal filtered Brownian pair
`IsFilteredCorrelatedBrownian ℱ 0 B B_tilde P` and `lam, xi ∈ LocallyBrownianIntegrable ℱ P`,
`hobsonDensity hB hBtilde lam xi` is a nonnegative `(ℱ, P)`-supermartingale. -/
theorem supermartingale_hobsonDensity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hBBt : IsFilteredCorrelatedBrownian ℱ 0 B B_tilde P)
    {lam xi : ℝ≥0 → Ω → ℝ}
    (hlam : LocallyBrownianIntegrable ℱ P lam)
    (hxi : LocallyBrownianIntegrable ℱ P xi) :
    Supermartingale (hobsonDensity hBBt.isFilteredPreBrownianReal_fst
      hBBt.isFilteredPreBrownianReal_snd lam xi) ℱ P := by
  classical
  have : IsProbabilityMeasure P := hBBt.isProbabilityMeasure
  let hB := hBBt.isFilteredPreBrownianReal_fst
  let hBt := hBBt.isFilteredPreBrownianReal_snd
  have hcB := hBBt.ae_continuous_fst; have hcBt := hBBt.ae_continuous_snd
  obtain ⟨B', hBp, hB'_bm, hB', hBB'⟩ :=
    hB.exists_isStronglyPredictable_isBrownianReal_indist hcB
  obtain ⟨Bt', hBtp, hBt'_bm, hBt', hBtBt'⟩ :=
    hBt.exists_isStronglyPredictable_isBrownianReal_indist hcBt
  have hBBt' : IsFilteredCorrelatedBrownian ℱ 0 B' Bt' P :=
    ((hBBt.congr_snd hBtBt' hBtp.stronglyAdapted.adapted).symm.congr_snd
      hBB' hBp.stronglyAdapted.adapted).symm
  let Z := hobsonDensity hB hBt lam xi
  have hZ_pred : IsStronglyPredictable ℱ Z :=
    StronglyMeasurable.mul
      (hB.isStronglyPredictable_stochasticExp hlam.neg.isStronglyPredictable)
      (hBt.isStronglyPredictable_stochasticExp hxi.neg.isStronglyPredictable)
  have hZ_adp : StronglyAdapted ℱ Z := hZ_pred.stronglyAdapted
  obtain ⟨τ₁, hτ₁_loc, _, hτ₁_pos, hτ₁_qv⟩ := exists_isLocalizingSequence_itoQuadVar_le hlam.neg
  obtain ⟨τ₂, hτ₂_loc, _, hτ₂_pos, hτ₂_qv⟩ := exists_isLocalizingSequence_itoQuadVar_le hxi.neg
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ τ₁ n ⊓ τ₂ n
  have hτ_loc : IsLocalizingSequence ℱ τ P := hτ₁_loc.min hτ₂_loc
  have hτ_pos (n : ℕ) (ω : Ω) : (0 : WithTop ℝ≥0) < τ n ω :=
    lt_min (hτ₁_pos n ω) (hτ₂_pos n ω)
  let Hn (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ n ω then (-lam) s ω else 0
  let Gn (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ n ω then (-xi) s ω else 0
  have hHn (n : ℕ) : LocallyBrownianIntegrable ℱ P (Hn n) :=
    hlam.neg.ite_le (hτ_loc.isStoppingTime n)
  have hGn (n : ℕ) : LocallyBrownianIntegrable ℱ P (Gn n) :=
    hxi.neg.ite_le (hτ_loc.isStoppingTime n)
  let Mn (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
    hB.stochasticExp (Hn n) t ω * hBt.stochasticExp (Gn n) t ω
  have hMn_mart (n : ℕ) : Martingale (Mn n) ℱ P := by
    have hMn'_mart := martingale_stochasticExp_mul_levyComplexExp_of_itoQuadVar_le hBBt' hBp hBtp
      (hHn n) (hGn n) (M := (n : ℝ) + 1)
      (fun u ↦ (itoQuadVar_ite_le_min_le hlam.neg (hτ₁_loc.isStoppingTime n)
        (hτ₂_loc.isStoppingTime n) (hτ₁_qv n)).mono fun ω hω ↦ hω u)
      (fun u ↦ (itoQuadVar_ite_le_min_le hxi.neg (hτ₂_loc.isStoppingTime n)
        (hτ₁_loc.isStoppingTime n) (hτ₂_qv n)).mono fun ω hω ↦ by
          simpa only [inf_comm] using hω u) 0 0
    have hre_mart : Martingale (fun t ω ↦
        hB'.stochasticExp (Hn n) t ω * hBt'.stochasticExp (Gn n) t ω) ℱ P :=
      (martingale_re_of_complex hMn'_mart).congr
        ((hB'.stronglyAdapted_stochasticExp (hHn n).isStronglyPredictable).mul
          (hBt'.stronglyAdapted_stochasticExp (hGn n).isStronglyPredictable))
        fun t ↦ .of_forall fun ω ↦ by
          simp only [levyComplexExp_zero_left, Pi.one_apply, mul_one, ← Complex.ofReal_mul,
            Complex.ofReal_re]
    have hcong : (fun t ω ↦ hB'.stochasticExp (Hn n) t ω * hBt'.stochasticExp (Gn n) t ω) ≡ᵐ[P]
        Mn n := by
      filter_upwards [stochasticExp_congr_driver_indist hB' hB'_bm.2 hB hcB hBB' (hHn n),
        stochasticExp_congr_driver_indist hBt' hBt'_bm.2 hBt hcBt hBtBt' (hGn n)] with ω h1 h2 t
      simp only [Mn, h1 t, h2 t]
    exact hre_mart.congr ((hB.stronglyAdapted_stochasticExp (hHn n).isStronglyPredictable).mul
      (hBt.stronglyAdapted_stochasticExp (hGn n).isStronglyPredictable)) fun t ↦ hcong.ae_eq_eval t
  have hloc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ Z P :=
    hZ_pred.isStronglyProgressive.locally_martingale_of_ae_stopped_eq hτ_loc hMn_mart fun n t ↦ by
      filter_upwards
        [(hB.stoppedProcess_stochasticExp_indist hcB hlam.neg
          (hτ_loc.isStoppingTime n)).ae_eq_eval t,
         (hBt.stoppedProcess_stochasticExp_indist hcBt hxi.neg
          (hτ_loc.isStoppingTime n)).ae_eq_eval t] with ω h1 h2
      rw [stoppedProcess_indicator_comm']
      change Mn n t ω =
        {ω' | (⊥ : WithTop ℝ≥0) < τ n ω'}.indicator (stoppedProcess Z (τ n) t) ω
      rw [indicator_of_mem (hτ_pos n ω)]
      exact congrArg₂ (· * ·) h1.symm h2.symm
  have h0_int : Integrable (Z 0) P :=
    (integrable_const (1 : ℝ)).congr (hobsonDensity_zero_ae_eq hB hBt hcB hcBt hlam hxi).symm
  exact hZ_adp.supermartingale_of_locally_martingale_of_nonneg hloc
    (.of_forall fun ω t ↦ hobsonDensity_nonneg hB hBt lam xi t ω) h0_int

/-- Every two-factor Hobson density has expectation at most `1` at every time `t`. -/
theorem integral_hobsonDensity_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hBBt : IsFilteredCorrelatedBrownian ℱ 0 B B_tilde P)
    {lam xi : ℝ≥0 → Ω → ℝ}
    (hlam : LocallyBrownianIntegrable ℱ P lam)
    (hxi : LocallyBrownianIntegrable ℱ P xi) (t : ℝ≥0) :
    ∫ ω, hobsonDensity hBBt.isFilteredPreBrownianReal_fst
      hBBt.isFilteredPreBrownianReal_snd lam xi t ω ∂P ≤ 1 := by
  have : IsProbabilityMeasure P := hBBt.isProbabilityMeasure
  let hB := hBBt.isFilteredPreBrownianReal_fst
  let hBt := hBBt.isFilteredPreBrownianReal_snd
  have hle := (supermartingale_hobsonDensity hBBt hlam hxi).setIntegral_le (i := 0) (j := t)
    bot_le MeasurableSet.univ
  simp only [setIntegral_univ] at hle
  refine hle.trans_eq ?_
  rw [integral_congr_ae (hobsonDensity_zero_ae_eq hB hBt hBBt.ae_continuous_fst
    hBBt.ae_continuous_snd hlam hxi)]
  simp

/-- The horizon-stopped two-factor Hobson density `t ↦ hobsonDensity hB hBt lam xi (min t T)` is
a true `(ℱ, P)`-martingale if and only if `∫ ω, hobsonDensity hB hBt lam xi T ω ∂P = 1`. -/
theorem martingale_hobsonDensity_min_iff_integral_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hBBt : IsFilteredCorrelatedBrownian ℱ 0 B B_tilde P)
    {lam xi : ℝ≥0 → Ω → ℝ}
    (hlam : LocallyBrownianIntegrable ℱ P lam)
    (hxi : LocallyBrownianIntegrable ℱ P xi) (T : ℝ≥0) :
    Martingale (fun t ↦ hobsonDensity hBBt.isFilteredPreBrownianReal_fst
      hBBt.isFilteredPreBrownianReal_snd lam xi (min t T)) ℱ P ↔
      ∫ ω, hobsonDensity hBBt.isFilteredPreBrownianReal_fst
        hBBt.isFilteredPreBrownianReal_snd lam xi T ω ∂P = 1 := by
  have : IsProbabilityMeasure P := hBBt.isProbabilityMeasure
  let hB := hBBt.isFilteredPreBrownianReal_fst
  let hBt := hBBt.isFilteredPreBrownianReal_snd
  let Z := hobsonDensity hB hBt lam xi
  have hsup := supermartingale_hobsonDensity hBBt hlam hxi
  constructor
  · intro hmart
    have h0 := hmart.setIntegral_eq (i := 0) (j := T) bot_le MeasurableSet.univ
    simp only [setIntegral_univ, min_self, show min (0 : ℝ≥0) T = 0 from min_eq_left bot_le] at h0
    rw [← h0, integral_congr_ae (hobsonDensity_zero_ae_eq hB hBt hBBt.ae_continuous_fst
      hBBt.ae_continuous_snd hlam hxi)]
    simp
  · intro hT1
    refine ⟨fun t ↦ (hsup.stronglyAdapted (min t T)).mono (ℱ.mono (min_le_left t T)),
      fun s t hst ↦ ?_⟩
    have hce_le : P[Z (min t T) | ℱ s] ≤ᵐ[P] Z (min s T) := by
      rcases le_total s T with hsT | hTs
      · simpa only [min_eq_left hsT] using hsup.2.1 (min s T) (min t T) (min_le_min_right T hst)
      · simp only [min_eq_right hTs, min_eq_right (hTs.trans hst)]
        exact (Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s)
          ((hsup.stronglyAdapted T).mono (ℱ.mono hTs)) (hsup.integrable T))).le
    have hint_eq (u : ℝ≥0) (hu : u ≤ T) : ∫ ω, Z u ω ∂P = 1 :=
      le_antisymm (integral_hobsonDensity_le_one hBBt hlam hxi u) <| by
        rw [← hT1]; simpa only [setIntegral_univ] using hsup.setIntegral_le hu MeasurableSet.univ
    have hdiff_zero : ∫ ω, (Z (min s T) ω - P[Z (min t T) | ℱ s] ω) ∂P = 0 := by
      rw [integral_sub (hsup.integrable (min s T)) integrable_condExp,
        integral_condExp (ℱ.le s), hint_eq _ (min_le_right s T),
        hint_eq _ (min_le_right t T), sub_self]
    exact ((integral_eq_zero_iff_of_nonneg_ae (hce_le.mono fun _ hω ↦ sub_nonneg.mpr hω)
      ((hsup.integrable (min s T)).sub integrable_condExp)).mp hdiff_zero).mono
      fun _ hω ↦ (sub_eq_zero.mp hω).symm

private lemma setIntegral_twoFactor_girsanov_mul_min {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hBBt : IsFilteredCorrelatedBrownian ℱ 0 B B_tilde P)
    {lam xi : ℝ≥0 → Ω → ℝ} (hlam : LocallyBrownianIntegrable ℱ P lam)
    (hxi : LocallyBrownianIntegrable ℱ P xi) {T : ℝ≥0}
    (hZ_one : ∫ ω, hobsonDensity hBBt.isFilteredPreBrownianReal_fst
      hBBt.isFilteredPreBrownianReal_snd lam xi T ω ∂P = 1)
    (θ₁ θ₂ : ℝ) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    let hB := hBBt.isFilteredPreBrownianReal_fst
    let hBt := hBBt.isFilteredPreBrownianReal_snd
    let Z := hobsonDensity hB hBt lam xi
    ∫ ω in A, levyComplexExp θ₁ (girsanovDrift B (-lam) T) t ω *
        levyComplexExp θ₂ (girsanovDrift B_tilde (-xi) T) t ω *
        (Z (min t T) ω : ℂ) ∂P =
      ∫ ω in A, levyComplexExp θ₁ (girsanovDrift B (-lam) T) s ω *
        levyComplexExp θ₂ (girsanovDrift B_tilde (-xi) T) s ω *
        (Z (min s T) ω : ℂ) ∂P := by
  classical
  have : IsProbabilityMeasure P := hBBt.isProbabilityMeasure
  let hB := hBBt.isFilteredPreBrownianReal_fst
  let hBt := hBBt.isFilteredPreBrownianReal_snd
  have hcB := hBBt.ae_continuous_fst; have hcBt := hBBt.ae_continuous_snd
  obtain ⟨B', hBp, hB'_bm, hB', hBB'⟩ :=
    hB.exists_isStronglyPredictable_isBrownianReal_indist hcB
  obtain ⟨Bt', hBtp, hBt'_bm, hBt', hBtBt'⟩ :=
    hBt.exists_isStronglyPredictable_isBrownianReal_indist hcBt
  have hBBt' : IsFilteredCorrelatedBrownian ℱ 0 B' Bt' P :=
    ((hBBt.congr_snd hBtBt' hBtp.stronglyAdapted.adapted).symm.congr_snd
      hBB' hBp.stronglyAdapted.adapted).symm
  have hZ_mart := (martingale_hobsonDensity_min_iff_integral_eq_one hBBt hlam hxi T).mpr hZ_one
  let Ht (r : ℝ≥0) (ω : Ω) : ℝ := if r ≤ T then (-lam) r ω else 0
  let Gt (r : ℝ≥0) (ω : Ω) : ℝ := if r ≤ T then (-xi) r ω else 0
  have hHt : LocallyBrownianIntegrable ℱ P Ht := hlam.neg.ite_le_const T
  have hGt : LocallyBrownianIntegrable ℱ P Gt := hxi.neg.ite_le_const T
  let Z' : ℝ≥0 → Ω → ℝ := fun u ω ↦ hB'.stochasticExp Ht u ω * hBt'.stochasticExp Gt u ω
  have hZ'_ae (u : ℝ≥0) : Z' u =ᵐ[P] hobsonDensity hB hBt lam xi (min u T) := by
    have hite1 : (fun (r : ℝ≥0) ω ↦ if (r : WithTop ℝ≥0) ≤ T then (-lam) r ω else 0) = Ht := by
      ext r ω; simp only [Ht, WithTop.coe_le_coe]
    have hite2 : (fun (r : ℝ≥0) ω ↦ if (r : WithTop ℝ≥0) ≤ T then (-xi) r ω else 0) = Gt := by
      ext r ω; simp only [Gt, WithTop.coe_le_coe]
    have hs1 := (hB'.stoppedProcess_stochasticExp_indist hB'_bm.2 hlam.neg
      (isStoppingTime_const ℱ T)).ae_eq_eval u
    have hs2 := (hBt'.stoppedProcess_stochasticExp_indist hBt'_bm.2 hxi.neg
      (isStoppingTime_const ℱ T)).ae_eq_eval u
    rw [hite1] at hs1; rw [hite2] at hs2
    filter_upwards [hs1, hs2,
      (stochasticExp_congr_driver_indist hB' hB'_bm.2 hB hcB hBB' hlam.neg).ae_eq_eval (min u T),
      (stochasticExp_congr_driver_indist hBt' hBt'_bm.2 hBt hcBt hBtBt' hxi.neg).ae_eq_eval
        (min u T)] with ω h1 h2 h3 h4
    have hst_min (F : ℝ≥0 → Ω → ℝ) :
        stoppedProcess F (fun _ ↦ (T : WithTop ℝ≥0)) u ω = F (min u T) ω := by
      by_cases hu : u ≤ T
      · have hle : (u : WithTop ℝ≥0) ≤ (fun _ : Ω ↦ (T : WithTop ℝ≥0)) ω :=
          WithTop.coe_le_coe.mpr hu
        rw [stoppedProcess_eq_of_le (τ := fun _ : Ω ↦ (T : WithTop ℝ≥0)) hle, min_eq_left hu]
      · have hge : (fun _ : Ω ↦ (T : WithTop ℝ≥0)) ω ≤ (u : WithTop ℝ≥0) :=
          WithTop.coe_le_coe.mpr (le_of_not_ge hu)
        rw [stoppedProcess_eq_of_ge (τ := fun _ : Ω ↦ (T : WithTop ℝ≥0)) hge,
          min_eq_right (le_of_not_ge hu)]; rfl
    change hB'.stochasticExp Ht u ω * hBt'.stochasticExp Gt u ω =
      hB.stochasticExp (-lam) (min u T) ω * hBt.stochasticExp (-xi) (min u T) ω
    rw [← h1, ← h2, hst_min, hst_min, h3, h4]
  let M_target (u : ℝ≥0) (ω : Ω) : ℂ :=
    (Z' u ω : ℂ) * levyComplexExp θ₁ (fun r ω' ↦ B' r ω' - ∫ s in Ioc 0 r, Ht s ω' ∂nnvolume) u ω *
      levyComplexExp θ₂ (fun r ω' ↦ Bt' r ω' - ∫ s in Ioc 0 r, Gt s ω' ∂nnvolume) u ω
  have hM_congr (u : ℝ≥0) :
      ∫ ω in A, levyComplexExp θ₁ (girsanovDrift B (-lam) T) u ω *
        levyComplexExp θ₂ (girsanovDrift B_tilde (-xi) T) u ω *
        (hobsonDensity hB hBt lam xi (min u T) ω : ℂ) ∂P =
      ∫ ω in A, M_target u ω ∂P := by
    refine setIntegral_congr_ae (ℱ.le s A hA) ?_
    filter_upwards [hZ'_ae u, setIntegral_ite_le_const hlam.neg T u,
      setIntegral_ite_le_const hxi.neg T u,
      (girsanovDrift_congr_driver_indist hBB' (-lam) T).ae_eq_eval u,
      (girsanovDrift_congr_driver_indist hBtBt' (-xi) T).ae_eq_eval u] with
      ω hZ hd1 hd2 hB_eq hBt_eq _
    dsimp only [M_target]
    have hhd1 : (∫ s in Ioc 0 u, Ht s ω ∂nnvolume) = ∫ s in Ioc 0 (min u T), (-lam) s ω ∂nnvolume :=
      hd1
    have hhd2 : (∫ s in Ioc 0 u, Gt s ω ∂nnvolume) = ∫ s in Ioc 0 (min u T), (-xi) s ω ∂nnvolume :=
      hd2
    simp only [levyComplexExp_apply]
    rw [hZ, ← hB_eq, ← hBt_eq, girsanovDrift_apply, girsanovDrift_apply, ← hhd1, ← hhd2]; ring
  have hgoal : ∫ ω in A, M_target t ω ∂P = ∫ ω in A, M_target s ω ∂P := by
    obtain ⟨τ₁, hτ₁_loc, _, _, hτ₁_qv⟩ := exists_isLocalizingSequence_itoQuadVar_le hHt
    obtain ⟨τ₂, hτ₂_loc, _, _, hτ₂_qv⟩ := exists_isLocalizingSequence_itoQuadVar_le hGt
    let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ τ₁ n ⊓ τ₂ n
    have hτ_loc : IsLocalizingSequence ℱ τ P := hτ₁_loc.min hτ₂_loc
    let Hn (n : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ := if (r : WithTop ℝ≥0) ≤ τ n ω then Ht r ω else 0
    let Gn (n : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ := if (r : WithTop ℝ≥0) ≤ τ n ω then Gt r ω else 0
    have hHn (n : ℕ) : LocallyBrownianIntegrable ℱ P (Hn n) := hHt.ite_le (hτ_loc.isStoppingTime n)
    have hGn (n : ℕ) : LocallyBrownianIntegrable ℱ P (Gn n) := hGt.ite_le (hτ_loc.isStoppingTime n)
    have hM_any (a b : ℝ) (n : ℕ) : Martingale (fun u ω ↦
        (hB'.stochasticExp (Hn n) u ω * hBt'.stochasticExp (Gn n) u ω : ℂ) *
          levyComplexExp a (fun r ω' ↦ B' r ω' - ∫ s in Ioc 0 r, Hn n s ω' ∂nnvolume) u ω *
          levyComplexExp b (fun r ω' ↦ Bt' r ω' - ∫ s in Ioc 0 r, Gn n s ω' ∂nnvolume) u ω) ℱ P :=
      martingale_stochasticExp_mul_levyComplexExp_of_itoQuadVar_le hBBt' hBp hBtp
        (hHn n) (hGn n) (M := (n : ℝ) + 1)
        (fun u ↦ itoQuadVar_ite_le_min_le hHt (hτ₁_loc.isStoppingTime n)
          (hτ₂_loc.isStoppingTime n) (hτ₁_qv n) |>.mono fun ω hω ↦ hω u)
        (fun u ↦ itoQuadVar_ite_le_min_le hGt (hτ₂_loc.isStoppingTime n)
          (hτ₁_loc.isStoppingTime n) (hτ₂_qv n) |>.mono fun ω hω ↦ by
            simpa only [inf_comm] using hω u) a b
    let Mn (n : ℕ) (u : ℝ≥0) (ω : Ω) : ℂ :=
      (hB'.stochasticExp (Hn n) u ω * hBt'.stochasticExp (Gn n) u ω : ℂ) *
        levyComplexExp θ₁ (fun r ω' ↦ B' r ω' - ∫ s in Ioc 0 r, Hn n s ω' ∂nnvolume) u ω *
        levyComplexExp θ₂ (fun r ω' ↦ Bt' r ω' - ∫ s in Ioc 0 r, Gn n s ω' ∂nnvolume) u ω
    have hMn_mart (n : ℕ) : Martingale (Mn n) ℱ P := hM_any θ₁ θ₂ n
    have hZn_mart (n : ℕ) :
        Martingale (fun u ω ↦ hB'.stochasticExp (Hn n) u ω * hBt'.stochasticExp (Gn n) u ω)
          ℱ P :=
      (martingale_re_of_complex (hM_any 0 0 n)).congr
        ((hB'.stronglyAdapted_stochasticExp (hHn n).isStronglyPredictable).mul
          (hBt'.stronglyAdapted_stochasticExp (hGn n).isStronglyPredictable))
        fun u ↦ .of_forall fun ω ↦ by
          simp only [levyComplexExp_zero_left, Pi.one_apply, mul_one, ← Complex.ofReal_mul,
            Complex.ofReal_re]
    have hZn_one (n : ℕ) (u : ℝ≥0) :
        ∫ ω, hB'.stochasticExp (Hn n) u ω * hBt'.stochasticExp (Gn n) u ω ∂P = 1 := by
      have heq := (hZn_mart n).setIntegral_eq (zero_le (a := u)) MeasurableSet.univ
      simp only [setIntegral_univ] at heq
      have h0 :
          (fun ω ↦ hB'.stochasticExp (Hn n) 0 ω * hBt'.stochasticExp (Gn n) 0 ω) =ᵐ[P] 1 := by
        filter_upwards [hB'.stochasticExp_zero_time_ae_eq hB'_bm.2 (hHn n),
          hBt'.stochasticExp_zero_time_ae_eq hBt'_bm.2 (hGn n)] with ω h1 h2
        have h1' : hB'.stochasticExp (Hn n) 0 ω = 1 := h1
        have h2' : hBt'.stochasticExp (Gn n) 0 ω = 1 := h2
        change hB'.stochasticExp (Hn n) 0 ω * hBt'.stochasticExp (Gn n) 0 ω = 1
        rw [h1', h2', mul_one]
      rw [← heq, integral_congr_ae h0]; simp
    have hZ'_one (u : ℝ≥0) : ∫ ω, Z' u ω ∂P = 1 := by
      have heq := hZ_mart.setIntegral_eq (zero_le (a := u)) MeasurableSet.univ
      simp only [setIntegral_univ, min_eq_left (zero_le (a := T))] at heq
      rw [integral_congr_ae (hZ'_ae u), ← heq,
        integral_congr_ae (hobsonDensity_zero_ae_eq hB hBt hcB hcBt hlam hxi)]
      simp
    have hconv (u : ℝ≥0) :
        Tendsto (fun n ↦ ∫ ω in A, Mn n u ω ∂P) atTop (𝓝 (∫ ω in A, M_target u ω ∂P)) := by
      let C : ℝ := Real.exp (θ₁ ^ 2 * (u : ℝ) / 2) * Real.exp (θ₂ ^ 2 * (u : ℝ) / 2)
      have hC0 : 0 ≤ C := by positivity
      have hM_aesm : AEStronglyMeasurable (M_target u) P := by
        have hZ_aesm : AEStronglyMeasurable (Z' u) P :=
          (((hB'.stronglyAdapted_stochasticExp hHt.isStronglyPredictable u).mul
            (hBt'.stronglyAdapted_stochasticExp hGt.isStronglyPredictable u)).mono
            (ℱ.le u)).aestronglyMeasurable
        have hX_adp : Adapted ℱ (fun r ω' ↦ B' r ω' - ∫ s in Ioc 0 r, Ht s ω' ∂nnvolume) :=
          fun r ↦ (hB'.adapted r).sub (((isStronglyPredictable_integral_Ioc
            hHt.isStronglyPredictable).stronglyAdapted r).measurable)
        have hY_adp : Adapted ℱ (fun r ω' ↦ Bt' r ω' - ∫ s in Ioc 0 r, Gt s ω' ∂nnvolume) :=
          fun r ↦ (hBt'.adapted r).sub (((isStronglyPredictable_integral_Ioc
            hGt.isStronglyPredictable).stronglyAdapted r).measurable)
        exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable hZ_aesm).mul
          (((hX_adp.stronglyAdapted_levyComplexExp θ₁ u).mono (ℱ.le u)).aestronglyMeasurable)).mul
          (((hY_adp.stronglyAdapted_levyComplexExp θ₂ u).mono (ℱ.le u)).aestronglyMeasurable)
      have hZ'_int : Integrable (Z' u) P := (hZ_mart.integrable u).congr (hZ'_ae u).symm
      have hnorm_n (n : ℕ) (ω : Ω) : ‖Mn n u ω‖ =
          C * (hB'.stochasticExp (Hn n) u ω * hBt'.stochasticExp (Gn n) u ω) := by
        dsimp only [Mn, C]
        rw [norm_mul, norm_mul, norm_levyComplexExp, norm_levyComplexExp, ← Complex.ofReal_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
            (hB'.stochasticExp_nonneg _ _ _) (hBt'.stochasticExp_nonneg _ _ _))]; ring
      have hnorm_t (ω : Ω) : ‖M_target u ω‖ = C * Z' u ω := by
        dsimp only [M_target, C, Z']
        rw [norm_mul, norm_mul, norm_levyComplexExp, norm_levyComplexExp,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
            (hB'.stochasticExp_nonneg _ _ _) (hBt'.stochasticExp_nonneg _ _ _))]; ring
      have hae_ev : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
          hB'.stochasticExp (Hn n) u ω * hBt'.stochasticExp (Gn n) u ω = Z' u ω ∧
          Mn n u ω = M_target u ω := by
        filter_upwards [hτ_loc.tendsto_top,
          ae_all_iff.mpr fun n ↦ (hB'.stoppedProcess_stochasticExp_indist hB'_bm.2 hHt
            (hτ_loc.isStoppingTime n)).ae_eq_eval u,
          ae_all_iff.mpr fun n ↦ (hBt'.stoppedProcess_stochasticExp_indist hBt'_bm.2 hGt
            (hτ_loc.isStoppingTime n)).ae_eq_eval u] with ω htop h1 h2
        filter_upwards [htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top u))] with n hn
        have hs1 := h1 n; rw [stoppedProcess_eq_of_le hn.le] at hs1
        have hs2 := h2 n; rw [stoppedProcess_eq_of_le hn.le] at hs2
        have hd1 : ∫ s in Ioc 0 u, Hn n s ω ∂nnvolume = ∫ s in Ioc 0 u, Ht s ω ∂nnvolume :=
          setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
            ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hn.le)
        have hd2 : ∫ s in Ioc 0 u, Gn n s ω ∂nnvolume = ∫ s in Ioc 0 u, Gt s ω ∂nnvolume :=
          setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
            ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hn.le)
        refine ⟨?_, ?_⟩
        · dsimp only [Z']; rw [← hs1, ← hs2]
        · dsimp only [Mn, M_target, Z']
          simp only [levyComplexExp_apply]
          rw [← hs1, ← hs2, hd1, hd2, Complex.ofReal_mul]
      refine tendsto_setIntegral_of_ae_tendsto_of_norm_le_eq_integral
        (u := fun n ω ↦ C * (hB'.stochasticExp (Hn n) u ω * hBt'.stochasticExp (Gn n) u ω))
        (v := fun ω ↦ C * Z' u ω)
        (fun n ↦ ((hMn_mart n).stronglyAdapted u).mono (ℱ.le u) |>.aestronglyMeasurable)
        hM_aesm (fun n ↦ ((hZn_mart n).integrable u).const_mul C) (hZ'_int.const_mul C)
        (fun n ↦ .of_forall fun ω ↦ mul_nonneg hC0 (mul_nonneg (hB'.stochasticExp_nonneg _ _ _)
          (hBt'.stochasticExp_nonneg _ _ _)))
        (.of_forall fun ω ↦ mul_nonneg hC0 (mul_nonneg (hB'.stochasticExp_nonneg _ _ _)
          (hBt'.stochasticExp_nonneg _ _ _)))
        (fun n ↦ .of_forall fun ω ↦ (hnorm_n n ω).le) (.of_forall fun ω ↦ (hnorm_t ω).le)
        (hae_ev.mono fun ω hω ↦ tendsto_const_nhds.congr' (hω.mono fun _ h ↦ h.2.symm))
        (hae_ev.mono fun ω hω ↦ tendsto_const_nhds.congr'
          (hω.mono fun _ h ↦ congrArg (C * ·) h.1.symm))
        (fun n ↦ by rw [integral_const_mul, integral_const_mul, hZn_one n u, hZ'_one u]) A
    exact tendsto_nhds_unique (hconv t) ((hconv s).congr fun n ↦ (hMn_mart n).setIntegral_eq hst hA)
  dsimp only; rw [hM_congr t, hM_congr s]; exact hgoal

/-- **Two-factor Girsanov theorem (Section 5, lines 381–383)**: for an orthogonal filtered
Brownian pair `IsFilteredCorrelatedBrownian ℱ 0 B B_tilde P` and locally Brownian-integrable
predictable drifts `lam, xi ∈ LocallyBrownianIntegrable ℱ P` with $\mathbb{E}[Z^\xi_T] = 1$,
the measure $Q^\xi = Z^\xi_T \cdot P$ (`hobsonMeasure P hB hBt lam xi T`) is a probability measure
equivalent to `P` under which $(B^\lambda, \tilde{B}^\xi)$ with
$B^\lambda_t = B_t + \int_0^{t \wedge T} \lambda_s\,ds$ and
$\tilde{B}^\xi_t = \tilde{B}_t + \int_0^{t \wedge T} \xi_s\,ds$ is an orthogonal filtered
Brownian pair `IsFilteredCorrelatedBrownian ℱ 0 B^\lambda \tilde{B}^\xi Q^\xi`. -/
theorem hobsonMeasure_girsanov_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hBBt : IsFilteredCorrelatedBrownian ℱ 0 B B_tilde P)
    {lam xi : ℝ≥0 → Ω → ℝ}
    (hlam : LocallyBrownianIntegrable ℱ P lam)
    (hxi : LocallyBrownianIntegrable ℱ P xi)
    {T : ℝ≥0}
    (hZ_one : ∫ ω, hobsonDensity hBBt.isFilteredPreBrownianReal_fst
      hBBt.isFilteredPreBrownianReal_snd lam xi T ω ∂P = 1) :
    let hB := hBBt.isFilteredPreBrownianReal_fst
    let hBt := hBBt.isFilteredPreBrownianReal_snd
    let Q := hobsonMeasure P hB hBt lam xi T
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredCorrelatedBrownian ℱ 0
        (girsanovDrift B (-lam) T) (girsanovDrift B_tilde (-xi) T) Q := by
  have : IsProbabilityMeasure P := hBBt.isProbabilityMeasure
  let hB := hBBt.isFilteredPreBrownianReal_fst
  let hBt := hBBt.isFilteredPreBrownianReal_snd
  let Z := hobsonDensity hB hBt lam xi
  let Q := hobsonMeasure P hB hBt lam xi T
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_hobsonMeasure hB hBt hZ_one
  have hQP : Q ≪ P := hobsonMeasure_absolutelyContinuous P hB hBt lam xi T
  have hZT_int : Integrable (Z T) P := integrable_of_integral_eq_one hZ_one
  have hPQ : P ≪ Q :=
    absolutelyContinuous_hobsonMeasure hB hBt hZT_int.aestronglyMeasurable.aemeasurable
  have hZT_nn : 0 ≤ᵐ[P] Z T := .of_forall fun ω ↦ hobsonDensity_nonneg hB hBt lam xi T ω
  have hZ_mart := (martingale_hobsonDensity_min_iff_integral_eq_one hBBt hlam hxi T).mpr hZ_one
  let X := girsanovDrift B (-lam) T
  let Y := girsanovDrift B_tilde (-xi) T
  have hX_sm : StronglyAdapted ℱ X := stronglyAdapted_girsanovDrift
    (fun t ↦ (hB.adapted t).stronglyMeasurable) hlam.neg.isStronglyPredictable T
  have hY_sm : StronglyAdapted ℱ Y := stronglyAdapted_girsanovDrift
    (fun t ↦ (hBt.adapted t).stronglyMeasurable) hxi.neg.isStronglyPredictable T
  have hX_adp : Adapted ℱ X := fun t ↦ (hX_sm t).measurable
  have hY_adp : Adapted ℱ Y := fun t ↦ (hY_sm t).measurable
  have hX0 : X 0 =ᵐ[Q] 0 := hQP.ae_eq <| hB.eval_zero_ae_eq_zero.mono fun ω hω ↦ by
    simp [X, girsanovDrift_apply, hω]
  have hY0 : Y 0 =ᵐ[Q] 0 := hQP.ae_eq <| hBt.eval_zero_ae_eq_zero.mono fun ω hω ↦ by
    simp [Y, girsanovDrift_apply, hω]
  have hprod_mart (θ₁ θ₂ : ℝ) :
      Martingale (fun t ω ↦ levyComplexExp θ₁ X t ω * levyComplexExp θ₂ Y t ω) ℱ Q := by
    have hsm : StronglyAdapted ℱ (fun t ω ↦ levyComplexExp θ₁ X t ω * levyComplexExp θ₂ Y t ω) :=
      fun t ↦ (hX_adp.stronglyAdapted_levyComplexExp θ₁ t).mul
        (hY_adp.stronglyAdapted_levyComplexExp θ₂ t)
    have hint_Q (u : ℝ≥0) : Integrable (fun ω ↦ levyComplexExp θ₁ X u ω *
        levyComplexExp θ₂ Y u ω) Q :=
      Integrable.of_bound ((hsm u).mono (ℱ.le u)).aestronglyMeasurable
        (Real.exp (θ₁ ^ 2 * (u : ℝ) / 2) * Real.exp (θ₂ ^ 2 * (u : ℝ) / 2))
        (.of_forall fun ω ↦ by
          rw [norm_mul, norm_levyComplexExp, norm_levyComplexExp])
    have hbayes (u : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ u] A) :
        ∫ ω in A, levyComplexExp θ₁ X u ω * levyComplexExp θ₂ Y u ω ∂Q =
          ∫ ω in A, levyComplexExp θ₁ X u ω * levyComplexExp θ₂ Y u ω * (Z (min u T) ω : ℂ) ∂P := by
      dsimp only [Q]
      rw [hobsonMeasure_def,
        setIntegral_girsanovMeasure_eq hZT_int.aestronglyMeasurable.aemeasurable
          hZT_nn (ℱ.le u A hA)]
      let B_bil : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip
      have hpull := condExp_stronglyMeasurable_bilin_of_bound B_bil (ℱ.le u) (hsm u) hZT_int
        (Real.exp (θ₁ ^ 2 * (u : ℝ) / 2) * Real.exp (θ₂ ^ 2 * (u : ℝ) / 2))
        (.of_forall fun ω ↦ by
          rw [norm_mul, norm_levyComplexExp, norm_levyComplexExp])
      have hcond_Z : P[Z T | ℱ u] =ᵐ[P] Z (min u T) := by
        have hmax : min (max u T) T = T := min_eq_right (le_max_right u T)
        simpa only [hmax] using hZ_mart.condExp_ae_eq (le_max_left u T)
      have hint_prod : Integrable (fun ω ↦
          Z T ω • (levyComplexExp θ₁ X u ω * levyComplexExp θ₂ Y u ω)) P :=
        (hZT_int.const_mul (Real.exp (θ₁ ^ 2 * (u : ℝ) / 2) *
          Real.exp (θ₂ ^ 2 * (u : ℝ) / 2))).mono'
          (hZT_int.aestronglyMeasurable.smul ((hsm u).mono (ℱ.le u)).aestronglyMeasurable)
          (.of_forall fun ω ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hobsonDensity_nonneg _ _ _ _ T ω),
              norm_mul, norm_levyComplexExp, norm_levyComplexExp, mul_comm])
      rw [← setIntegral_condExp (ℱ.le u) hint_prod hA]
      refine setIntegral_congr_ae (ℱ.le u A hA) ?_
      filter_upwards [hpull, hcond_Z] with ω hp hcZ _
      dsimp only [B_bil, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply] at hp
      rw [hp, hcZ, Complex.real_smul, mul_comm]
    refine ⟨hsm, fun s t hst ↦ (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint_Q t)
      (fun _ _ _ ↦ (hint_Q s).integrableOn) (fun A hA _ ↦ ?_)
      (hsm s).aestronglyMeasurable).symm⟩
    rw [hbayes s hA, hbayes t (ℱ.mono hst A hA)]
    exact (setIntegral_twoFactor_girsanov_mul_min hBBt hlam hxi hZ_one θ₁ θ₂ hst hA).symm
  have hX_Q : IsFilteredPreBrownianReal ℱ X Q :=
    (isFilteredPreBrownianReal_iff_forall_martingale_levyComplexExp hX_adp hX0).mpr fun r ↦ by
      simpa only [levyComplexExp_zero_left, Pi.one_apply, mul_one] using hprod_mart r 0
  have hY_Q : IsFilteredPreBrownianReal ℱ Y Q :=
    (isFilteredPreBrownianReal_iff_forall_martingale_levyComplexExp hY_adp hY0).mpr fun r ↦ by
      simpa only [levyComplexExp_zero_left, Pi.one_apply, one_mul] using hprod_mart 0 r
  let Wp : ℝ≥0 → Ω → ℝ := fun t ω ↦ (X t ω + Y t ω) / Real.sqrt 2
  let Wm : ℝ≥0 → Ω → ℝ := fun t ω ↦ (X t ω - Y t ω) / Real.sqrt 2
  have hWp_adp : Adapted ℱ Wp := fun t ↦ ((hX_adp t).add (hY_adp t)).div_const _
  have hWm_adp : Adapted ℱ Wm := fun t ↦ ((hX_adp t).sub (hY_adp t)).div_const _
  have hWp0 : Wp 0 =ᵐ[Q] 0 := by
    filter_upwards [hX0, hY0] with ω h1 h2; simp [Wp, h1, h2]
  have hWm0 : Wm 0 =ᵐ[Q] 0 := by
    filter_upwards [hX0, hY0] with ω h1 h2; simp [Wm, h1, h2]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hWp_Q : IsFilteredPreBrownianReal ℱ Wp Q :=
    (isFilteredPreBrownianReal_iff_forall_martingale_levyComplexExp hWp_adp hWp0).mpr fun r ↦ by
      have heq : levyComplexExp r Wp = fun t ω ↦
          levyComplexExp (r / Real.sqrt 2) X t ω * levyComplexExp (r / Real.sqrt 2) Y t ω := by
        ext t ω; simp only [levyComplexExp_apply, Wp, ← Complex.exp_add]; congr 1
        have hdiv : ((r : ℂ) / (Real.sqrt 2 : ℂ)) ^ 2 = (r : ℂ) ^ 2 / 2 := by rw [div_pow, hsq]
        push_cast; rw [hdiv]; ring
      rw [heq]; exact hprod_mart (r / Real.sqrt 2) (r / Real.sqrt 2)
  have hWm_Q : IsFilteredPreBrownianReal ℱ Wm Q :=
    (isFilteredPreBrownianReal_iff_forall_martingale_levyComplexExp hWm_adp hWm0).mpr fun r ↦ by
      have heq : levyComplexExp r Wm = fun t ω ↦
          levyComplexExp (r / Real.sqrt 2) X t ω * levyComplexExp (-(r / Real.sqrt 2)) Y t ω := by
        ext t ω; simp only [levyComplexExp_apply, Wm, ← Complex.exp_add]; congr 1
        have hdiv : ((r : ℂ) / (Real.sqrt 2 : ℂ)) ^ 2 = (r : ℂ) ^ 2 / 2 := by rw [div_pow, hsq]
        push_cast; rw [neg_sq, hdiv]; ring
      rw [heq]; exact hprod_mart (r / Real.sqrt 2) (-(r / Real.sqrt 2))
  have hmart_XY : Martingale (fun t ω ↦ X t ω * Y t ω - 0 * (t : ℝ)) ℱ Q := by
    refine ((hWp_Q.martingale_sq_sub.sub hWm_Q.martingale_sq_sub).smul (1 / 2 : ℝ)).congr
      (fun t ↦ (((hX_adp t).mul (hY_adp t)).sub measurable_const).stronglyMeasurable)
      fun t ↦ .of_forall fun ω ↦ ?_
    simp only [Wp, Wm, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, zero_mul, sub_zero, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  exact ⟨hQ_prob, hQP, hPQ, by norm_num, hQ_prob, hX_Q, hY_Q,
    hQP (ae_continuous_girsanovDrift hBBt.ae_continuous_fst hlam.neg T),
    hQP (ae_continuous_girsanovDrift hBBt.ae_continuous_snd hxi.neg T), hmart_XY⟩

end Papers.arxiv_2501_02396
end
