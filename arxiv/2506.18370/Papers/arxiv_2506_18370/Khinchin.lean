module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor J. Maciá, "Galton-Watson
   processes, simple varieties of trees and Khinchin families", arXiv:2506.18370,
   https://arxiv.org/abs/2506.18370. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.Hayman
public import PaperLib.Combinatorics.Analytic.OtterMeirMoon
public import PaperLib.Probability.BranchingProcess.Semigroup
public import PaperLib.Probability.GeneratingFunction.Khinchin.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Moments.Variance
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
import TauCeti.RingTheory.PowerSeries.Restricted

/-!
# Khinchin Families, Means, Variances, and $\mathcal{K}$, $\mathcal{K}^\star$, $\mathcal{K}_s$

This module formalizes Sections 1.1 and 2 of `arXiv:2506.18370` (Víctor J. Maciá,
*"Galton-Watson processes, simple varieties of trees and Khinchin families"*):

1. **Notation and coefficient period (Section 1.1)**: equality in distribution via Borel
   pushforwards on `ℝ` (`EqualInDistribution`), open/closed complex disks (`Metric.ball`,
   `Metric.closedBall`), and the coefficient period
   $Q_g = \gcd\{n \ge 1 : a_n \ne 0\} = \lim_{N \to \infty} \gcd\{1 \le n \le N : a_n \ne 0\}$.
2. **Class $\mathcal{K}$ and Khinchin families (Section 2)**: `InKhinchinClass`, the probability
   mass function `khinchinPMF`, the probability measure `khinchinLaw` (with `khinchinLaw f 0 =
   Measure.dirac 0`), its PGF $f(tz)/f(t)$, mean $m_f(t) = t f'(t)/f(t) = t \frac{d}{dt}\ln(f(t))$,
   variance $\sigma_f^2(t) = t m_f'(t) > 0$ for $t \in (0, R_f)$, strict monotonicity of $m_f$,
   and canonical bridges to `PowerSeries.IsKhinchin`, `PowerSeries.khinchinPMF`, and
   `PowerSeries.khinchinMeasure`.
3. **Class $\mathcal{K}^\star$ and shifted class $\mathcal{K}_s$ (Section 2.2)**: the limiting mean
   $M_f = \lim_{t \uparrow R_f} m_f(t)$, `InKhinchinStarClass` ($M_f > 1$), existence and
   uniqueness of the apex $\tau \in (0, R_f)$ with $m_f(\tau) = 1 \iff \tau f'(\tau) = f(\tau)$,
   the fact that $f \in \mathcal{K}^\star$ cannot be a degree-1 polynomial and satisfies
   $f''(\tau) > 0$, shifted series `InKhinchinShiftedClass`, `shiftedKhinchinLaw`, and the
   distributional shift identity $Y_t \overset{d}{=} X_t + N$.

## Main declarations

- `Papers.arxiv_2506_18370.EqualInDistribution`,
  `Papers.arxiv_2506_18370.coeffPeriod_eq_limit`
- `Papers.arxiv_2506_18370.InKhinchinClass`, `Papers.arxiv_2506_18370.khinchinPMF`,
  `Papers.arxiv_2506_18370.khinchinLaw`, `Papers.arxiv_2506_18370.pgf_khinchinLaw`
- `Papers.arxiv_2506_18370.offspringMean_khinchinLaw`,
  `Papers.arxiv_2506_18370.variance_khinchinLaw`
- `Papers.arxiv_2506_18370.InKhinchinClass.isKhinchin`,
  `Papers.arxiv_2506_18370.inKhinchinClass_iff_exists_isKhinchin`,
  `Papers.arxiv_2506_18370.khinchinPMF_eq_powerSeries_khinchinPMF`,
  `Papers.arxiv_2506_18370.khinchinLaw_map_natCast_eq_khinchinMeasure`
- `Papers.arxiv_2506_18370.limTiltedMean`, `Papers.arxiv_2506_18370.InKhinchinStarClass`,
  `Papers.arxiv_2506_18370.apex`,
  `Papers.arxiv_2506_18370.not_deg_one_of_inKhinchinStarClass`,
  `Papers.arxiv_2506_18370.deriv_deriv_evalAt_apex_pos`
- `Papers.arxiv_2506_18370.InKhinchinShiftedClass`,
  `Papers.arxiv_2506_18370.shiftedKhinchinPMF`,
  `Papers.arxiv_2506_18370.shiftedKhinchinLaw`,
  `Papers.arxiv_2506_18370.shiftedKhinchinLaw_eq_map_add`

## Source correspondence

- Section 1.1 (`main.tex:167-182`): `EqualInDistribution`,
  `coeffPeriod_eq_limit`.
- Section 2 (`main.tex:187-271`): `InKhinchinClass`,
  `khinchinPMF`, `khinchinLaw`, `pgf_khinchinLaw`, `offspringMean_khinchinLaw`,
  `tiltedMean_eq_mul_deriv_log`, `tiltedMean_eq_mul_deriv_log_of_nonneg`,
  `variance_khinchinLaw`, `tiltedVar_eq_mul_deriv_tiltedMean`,
  `tiltedVar_eq_mul_deriv_tiltedMean_of_nonneg`, `strictMonoOn_tiltedMean`,
  `InKhinchinClass.isKhinchin`, `inKhinchinClass_iff_exists_isKhinchin`,
  `khinchinPMF_eq_powerSeries_khinchinPMF`, `khinchinLaw_map_natCast_eq_khinchinMeasure`,
  `limTiltedMean`, `InKhinchinStarClass`, `inKhinchinStarClass_iff_existsUnique_apex`, `apex`,
  `not_deg_one_of_inKhinchinStarClass`, `deriv_deriv_evalAt_apex_pos`,
  `InKhinchinShiftedClass`, `shiftedKhinchinPMF`, `shiftedKhinchinLaw`,
  `shiftedKhinchinLaw_eq_map_add`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_18370

open Filter MeasureTheory PowerSeries ProbabilityTheory Set
open scoped ENNReal NNReal PowerSeries Topology

/-! ### Section 1.1: Notations and Coefficient Period -/

section Notations

/-- Equality in distribution `X ≟ Y` on Borel subsets of `ℝ`, matching Section 1.1
($\mathbf{P}(X \in B) = \mathbf{P}(Y \in B)$ for all Borel $B \subset \mathbb{R}$). -/
def EqualInDistribution {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) (X : Ω₁ → ℝ) (Y : Ω₂ → ℝ) : Prop :=
  ∀ B : Set ℝ, MeasurableSet B → μ₁ (X ⁻¹' B) = μ₂ (Y ⁻¹' B)

/-- Unfolding formula for `EqualInDistribution`. -/
theorem equalInDistribution_def {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) (X : Ω₁ → ℝ) (Y : Ω₂ → ℝ) :
    EqualInDistribution μ₁ μ₂ X Y ↔
      ∀ B : Set ℝ, MeasurableSet B → μ₁ (X ⁻¹' B) = μ₂ (Y ⁻¹' B) :=
  Iff.rfl

/-- Characterization of `EqualInDistribution` via equality of Borel pushforward measures. -/
@[simp, grind =]
theorem equalInDistribution_iff_map_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    EqualInDistribution μ₁ μ₂ X Y ↔ μ₁.map X = μ₂.map Y := by
  refine ⟨fun h ↦ Measure.ext fun B hB ↦ ?_, fun h B hB ↦ ?_⟩
  · rw [Measure.map_apply hX hB, Measure.map_apply hY hB]
    exact h B hB
  · rw [← Measure.map_apply hX hB, ← Measure.map_apply hY hB, h]

/-- Equality of `ℕ`-valued laws induces `EqualInDistribution` via `Nat.cast : ℕ → ℝ`. -/
theorem equalInDistribution_natCast_of_map_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {X : Ω₁ → ℕ} {Y : Ω₂ → ℕ}
    (hX : Measurable X) (hY : Measurable Y) (hmap : μ₁.map X = μ₂.map Y) :
    EqualInDistribution μ₁ μ₂ (fun ω ↦ (X ω : ℝ)) (fun ω ↦ (Y ω : ℝ)) := by
  have hX' : Measurable (fun ω ↦ (X ω : ℝ)) := measurable_from_top.comp hX
  have hY' : Measurable (fun ω ↦ (Y ω : ℝ)) := measurable_from_top.comp hY
  rw [equalInDistribution_iff_map_eq hX' hY']
  change μ₁.map (Nat.cast ∘ X) = μ₂.map (Nat.cast ∘ Y)
  rw [← Measure.map_map measurable_from_top hX, ← Measure.map_map measurable_from_top hY, hmap]

/-- Bridge from `ProbabilityTheory.IdentDistrib` to `EqualInDistribution`. -/
theorem identDistrib_to_equalInDistribution {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}
    (h : IdentDistrib X Y μ₁ μ₂) : EqualInDistribution μ₁ μ₂ X Y := fun B hB ↦ by
  rw [← Measure.map_apply_of_aemeasurable h.aemeasurable_fst hB,
    ← Measure.map_apply_of_aemeasurable h.aemeasurable_snd hB, h.map_eq]

/-- Coefficient period $Q_g = \gcd\{n \ge 1 : a_n \ne 0\} = \lim_{N \to \infty}
\gcd\{1 \le n \le N : a_n \ne 0\}$ when $g$ has positive coefficient period. -/
theorem coeffPeriod_eq_limit {R : Type*} [Semiring R] (g : R⟦X⟧) (hg : 0 < g.coeffPeriod) :
    Tendsto
      (fun N : ℕ ↦
        let _ := Classical.propDecidable
        ((Finset.Icc 1 N).filter (fun n ↦ coeff n g ≠ 0)).gcd id)
      atTop (𝓝 g.coeffPeriod) :=
  tendsto_const_nhds.congr' ((eventually_finset_Icc_gcd_eq_coeffPeriod hg).mono fun _ h ↦ h.symm)

end Notations

/-! ### Section 2: Class $\mathcal{K}$ and Khinchin Families -/

section ClassK

/-- The class $\mathcal{K}$ of non-constant real power series with nonnegative coefficients,
positive radius of convergence, and positive constant term $a_0 > 0$. -/
def InKhinchinClass (f : ℝ⟦X⟧) : Prop :=
  HasNonnegCoeffs f ∧ 0 < f.radius ∧ 0 < coeff 0 f ∧ ∃ n : ℕ, 1 ≤ n ∧ 0 < coeff n f

/-- Unfolding formula for `InKhinchinClass`. -/
theorem inKhinchinClass_def (f : ℝ⟦X⟧) :
    InKhinchinClass f ↔
      HasNonnegCoeffs f ∧ 0 < f.radius ∧ 0 < coeff 0 f ∧ ∃ n : ℕ, 1 ≤ n ∧ 0 < coeff n f := by
  rw [InKhinchinClass]

/-- `HasNonnegCoeffs` projection from `InKhinchinClass`. -/
theorem InKhinchinClass.hasNonnegCoeffs {f : ℝ⟦X⟧} (hf : InKhinchinClass f) :
    HasNonnegCoeffs f :=
  hf.1

/-- Positive radius of convergence for `f ∈ K`. -/
theorem InKhinchinClass.radius_pos {f : ℝ⟦X⟧} (hf : InKhinchinClass f) : 0 < f.radius :=
  hf.2.1

/-- Positivity of the constant coefficient $a_0 > 0$ for `f ∈ K`. -/
theorem InKhinchinClass.coeff_zero_pos {f : ℝ⟦X⟧} (hf : InKhinchinClass f) : 0 < coeff 0 f :=
  hf.2.2.1

/-- Invertibility of `constantCoeff f` for `f ∈ K`. -/
theorem InKhinchinClass.isUnit_constantCoeff {f : ℝ⟦X⟧} (hf : InKhinchinClass f) :
    IsUnit (constantCoeff f) :=
  isUnit_constantCoeff_of_coeff_zero_pos hf.coeff_zero_pos

/-- Existence of a strictly positive higher coefficient $a_n > 0$ ($n \ge 1$) for `f ∈ K`. -/
theorem InKhinchinClass.exists_pos_coeff_pos {f : ℝ⟦X⟧} (hf : InKhinchinClass f) :
    ∃ n : ℕ, 1 ≤ n ∧ 0 < coeff n f :=
  hf.2.2.2

/-- Every `f ∈ K` has at least two positive coefficients (`HasTwoPosCoeffs`). -/
theorem InKhinchinClass.hasTwoPosCoeffs {f : ℝ⟦X⟧} (hf : InKhinchinClass f) :
    HasTwoPosCoeffs f := by
  have hnn := hf.hasNonnegCoeffs
  obtain ⟨n, hn1, hnpos⟩ := hf.exists_pos_coeff_pos
  rw [hasTwoPosCoeffs_iff]
  exact ⟨hnn, 0, n, by omega, hf.coeff_zero_pos, hnpos⟩

/-- Every `f ∈ K` has strictly positive coefficient period $Q_f > 0$. -/
theorem InKhinchinClass.coeffPeriod_pos {f : ℝ⟦X⟧} (hf : InKhinchinClass f) :
    0 < f.coeffPeriod := by
  obtain ⟨n, hn1, hnpos⟩ := hf.exists_pos_coeff_pos
  exact (coeffPeriod_pos_iff f).2 ⟨n, hn1, hnpos.ne'⟩

/-- Every `f ∈ K` satisfies `f.OnOpenDisc R₀` whenever `ENNReal.ofReal R₀ ≤ f.radius`. -/
theorem InKhinchinClass.onOpenDisc_of_le_radius {f : ℝ⟦X⟧} (_hf : InKhinchinClass f) {R₀ : ℝ}
    (hR : ENNReal.ofReal R₀ ≤ f.radius) : f.OnOpenDisc R₀ :=
  onOpenDisc_of_ofReal_le_radius hR

/-- For any real `t` with `ENNReal.ofReal t < f.radius`, there is a strictly larger open disc
radius `R₀ > t` with `ENNReal.ofReal R₀ ≤ f.radius` and `f.OnOpenDisc R₀`. -/
theorem InKhinchinClass.exists_onOpenDisc_gt {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht : ENNReal.ofReal t < f.radius) :
    ∃ R₀ : ℝ, t < R₀ ∧ ENNReal.ofReal R₀ ≤ f.radius ∧ f.OnOpenDisc R₀ := by
  rcases eq_or_ne f.radius ⊤ with htop | hfin
  · refine ⟨t + 1, lt_add_one t, htop ▸ le_top, hf.onOpenDisc_of_le_radius (htop ▸ le_top)⟩
  · have hpos : 0 < f.radius.toReal :=
      ENNReal.toReal_pos ((zero_le.trans_lt ht).ne') hfin
    have hlt : t < f.radius.toReal := by
      rw [← ENNReal.ofReal_lt_ofReal_iff hpos, ENNReal.ofReal_toReal hfin]
      exact ht
    have hle : ENNReal.ofReal f.radius.toReal ≤ f.radius := (ENNReal.ofReal_toReal hfin).le
    exact ⟨f.radius.toReal, hlt, hle, hf.onOpenDisc_of_le_radius hle⟩

/-- For `f ∈ K`, `0 < f.evalAt t` on the entire interval `[0, R_f)`. -/
theorem InKhinchinClass.evalAt_pos {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < f.radius) : 0 < f.evalAt t := by
  have hnn := hf.hasNonnegCoeffs
  obtain ⟨R₀, htR₀, _, hdisc⟩ := hf.exists_onOpenDisc_gt ht
  exact evalAt_pos_of_coeff_zero_pos hf.coeff_zero_pos hdisc ht0 htR₀

/-- Termwise convergence `∑ coeff n f * t ^ n = f.evalAt t` inside `(-R_f, R_f)`. -/
theorem InKhinchinClass.hasSum_evalAt_real {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht : ENNReal.ofReal |t| < f.radius) :
    HasSum (fun n : ℕ ↦ coeff n f * t ^ n) (f.evalAt t) := by
  obtain ⟨R₀, htR₀, _, hdisc⟩ := hf.exists_onOpenDisc_gt ht
  have hnorm : ‖t‖ < R₀ := by rwa [Real.norm_eq_abs]
  simpa only [smul_eq_mul] using hdisc.hasSum_evalAt hnorm

/-- Strict positivity of the variance function `σ_f^2(t) > 0` for `f ∈ K` and `t ∈ (0, R_f)`. -/
theorem InKhinchinClass.tiltedVar_pos {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht0 : 0 < t) (ht : ENNReal.ofReal t < f.radius) : 0 < f.tiltedVar t := by
  have htwo := hf.hasTwoPosCoeffs
  obtain ⟨R₀, htR₀, _, hdisc⟩ := hf.exists_onOpenDisc_gt ht
  exact tiltedVar_pos_of_hasTwoPosCoeffs hdisc ht0 htR₀

/-- Strict positivity of the mean function `m_f(t) > 0` for `f ∈ K` and `t ∈ (0, R_f)`. -/
theorem InKhinchinClass.tiltedMean_pos {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht0 : 0 < t) (ht : ENNReal.ofReal t < f.radius) : 0 < f.tiltedMean t := by
  obtain ⟨R₀, htR₀, _, hdisc⟩ := hf.exists_onOpenDisc_gt ht
  obtain ⟨n, hn1, hnpos⟩ := hf.exists_pos_coeff_pos
  have hfpos : 0 < f.evalAt t := hf.evalAt_pos ht0.le ht
  have hnn : HasNonnegCoeffs f := hf.hasNonnegCoeffs
  have hdf_nn : HasNonnegCoeffs (d⁄dX f) := inferInstance
  have hterm : 0 < coeff (n - 1) (d⁄dX f) * t ^ (n - 1) := by
    have hcoeff : coeff (n - 1) (d⁄dX f) = (n : ℝ) * coeff n f := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Nat.succ_sub_one, coeff_derivative]
      push_cast
      ring
    rw [hcoeff]
    positivity
  have hdf_pos : 0 < (d⁄dX f).evalAt t :=
    hterm.trans_le (coeff_mul_pow_le_evalAt hdisc.derivative ht0.le htR₀ (n - 1))
  rw [tiltedMean_def]
  exact div_pos (mul_pos ht0 hdf_pos) hfpos

/-- Strict monotonicity of `m_f` on `[0, R₀)` whenever `ENNReal.ofReal R₀ ≤ f.radius`. -/
theorem InKhinchinClass.strictMonoOn_tiltedMean_Ico {f : ℝ⟦X⟧} (hf : InKhinchinClass f)
    {R₀ : ℝ} (hR : ENNReal.ofReal R₀ ≤ f.radius) :
    StrictMonoOn f.tiltedMean (Set.Ico 0 R₀) := by
  have htwo := hf.hasTwoPosCoeffs
  have hdisc : f.OnOpenDisc R₀ := hf.onOpenDisc_of_le_radius hR
  have hIoo := strictMonoOn_tiltedMean hdisc
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [tiltedMean_zero_right]
    have hyR : ENNReal.ofReal y < f.radius :=
      ((ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le (lt_of_le_of_lt hx.1 hxy) hy.2.le)).mpr
        hy.2).trans_le hR
    exact hf.tiltedMean_pos hxy hyR
  · exact hIoo ⟨hx0, hx.2⟩ ⟨hx0.trans hxy, hy.2⟩ hxy

/-- `tiltedMean` is strictly increasing on `{t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < f.radius}`. -/
theorem InKhinchinClass.strictMonoOn_tiltedMean {f : ℝ⟦X⟧} (hf : InKhinchinClass f) :
    StrictMonoOn f.tiltedMean {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < f.radius} := by
  intro x hx y hy hxy
  obtain ⟨R₀, hyR₀, hR₀, _⟩ := hf.exists_onOpenDisc_gt hy.2
  exact hf.strictMonoOn_tiltedMean_Ico hR₀ ⟨hx.1, hxy.trans hyR₀⟩ ⟨hy.1, hyR₀⟩ hxy

/-- Derivative identity $m_f(t) = t \frac{d}{dt} \ln(f(t))$ from Eq. (2.1). -/
theorem InKhinchinClass.tiltedMean_eq_mul_deriv_log {f : ℝ⟦X⟧} (hf : InKhinchinClass f)
    {t : ℝ} (ht0 : 0 < t) (ht : ENNReal.ofReal t < f.radius) :
    f.tiltedMean t = t * deriv (fun x : ℝ ↦ Real.log (f.evalAt x)) t := by
  obtain ⟨R₀, htR₀, _, hdisc⟩ := hf.exists_onOpenDisc_gt ht
  have hfpos : 0 < f.evalAt t := hf.evalAt_pos ht0.le ht
  have htabs : |t| < R₀ := by rwa [abs_of_pos ht0]
  have hd : HasDerivAt (fun x : ℝ ↦ Real.log (f.evalAt x))
      ((d⁄dX f).evalAt t / f.evalAt t) t :=
    (hdisc.hasDerivAt_evalAt htabs).log hfpos.ne'
  rw [hd.deriv, tiltedMean_def, mul_div_assoc']

/-- Derivative identity $\sigma_f^2(t) = t m_f'(t)$ from Eq. (2.1). -/
theorem InKhinchinClass.tiltedVar_eq_mul_deriv_tiltedMean {f : ℝ⟦X⟧} (hf : InKhinchinClass f)
    {t : ℝ} (ht0 : 0 < t) (ht : ENNReal.ofReal t < f.radius) :
    f.tiltedVar t = t * deriv f.tiltedMean t := by
  obtain ⟨R₀, htR₀, _, hdisc⟩ := hf.exists_onOpenDisc_gt ht
  have hfpos : 0 < f.evalAt t := hf.evalAt_pos ht0.le ht
  rw [deriv_tiltedMean hdisc ht0 htR₀ hfpos.ne', mul_div_cancel₀ _ ht0.ne']

/-- Derivative identity $m_f(t) = t \frac{d}{dt} \ln(f(t))$ on `[0, R_f)` from Eq. (2.1). -/
theorem InKhinchinClass.tiltedMean_eq_mul_deriv_log_of_nonneg {f : ℝ⟦X⟧} (hf : InKhinchinClass f)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < f.radius) :
    f.tiltedMean t = t * deriv (fun x : ℝ ↦ Real.log (f.evalAt x)) t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [tiltedMean_zero_right, zero_mul]
  · exact hf.tiltedMean_eq_mul_deriv_log ht_pos ht

/-- Derivative identity $\sigma_f^2(t) = t m_f'(t)$ on `[0, R_f)` from Eq. (2.1). -/
theorem InKhinchinClass.tiltedVar_eq_mul_deriv_tiltedMean_of_nonneg
    {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ} (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < f.radius) :
    f.tiltedVar t = t * deriv f.tiltedMean t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [tiltedVar_zero_right, zero_mul]
  · exact hf.tiltedVar_eq_mul_deriv_tiltedMean ht_pos ht

end ClassK

/-! ### Section 2: Khinchin PMF, Law, PGF, Mean, and Variance -/

section KhinchinFamily

/-- Inside `[0, R_f)`, the Khinchin series `∑ coeff n f * t ^ n` is summable. -/
theorem InKhinchinClass.summable_of_lt_radius {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < f.radius) :
    Summable fun n : ℕ ↦ coeff n f * t ^ n :=
  (hf.hasSum_evalAt_real (by rwa [abs_of_nonneg ht0])).summable

/-- Termwise convergence `∑ coeff n f * t ^ n = f.evalAt t` whenever the series is summable. -/
theorem InKhinchinClass.hasSum_evalAt_of_summable {f : ℝ⟦X⟧} (_hf : InKhinchinClass f) {t : ℝ}
    (hs : Summable fun n : ℕ ↦ coeff n f * t ^ n) :
    HasSum (fun n : ℕ ↦ coeff n f * t ^ n) (f.evalAt t) := by
  rw [evalAt_def]
  simpa only [smul_eq_mul] using hs.hasSum

/-- Strict positivity `0 < f.evalAt t` for `f ∈ K` whenever `t ≥ 0` and the series is summable
(including positive boundary points `t = R_f` where `f(R_f) < ∞`). -/
theorem InKhinchinClass.evalAt_pos_of_summable {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht0 : 0 ≤ t) (hs : Summable fun n : ℕ ↦ coeff n f * t ^ n) : 0 < f.evalAt t := by
  have hle : coeff 0 f * t ^ 0 ≤ f.evalAt t := by
    rw [← (hf.hasSum_evalAt_of_summable hs).tsum_eq]
    exact hs.le_tsum 0 fun k _ ↦
      mul_nonneg (hf.hasNonnegCoeffs.coeff_nonneg k) (pow_nonneg ht0 k)
  rw [pow_zero, mul_one] at hle
  exact hf.coeff_zero_pos.trans_le hle

private noncomputable def khinchinPMFOn (f : ℝ⟦X⟧) (t : ℝ)
    (hf : InKhinchinClass f) (ht0 : 0 ≤ t)
    (hs : Summable fun n : ℕ ↦ coeff n f * t ^ n) : PMF ℕ :=
  let hsum : HasSum (fun n : ℕ ↦ coeff n f * t ^ n / f.evalAt t) 1 := by
    have h1 := (hf.hasSum_evalAt_of_summable hs).div_const (f.evalAt t)
    rwa [div_self (hf.evalAt_pos_of_summable ht0 hs).ne'] at h1
  let p : ℕ → NNReal := fun n ↦
    ⟨coeff n f * t ^ n / f.evalAt t,
      div_nonneg (mul_nonneg (hf.hasNonnegCoeffs.coeff_nonneg n) (pow_nonneg ht0 n))
        (hf.evalAt_pos_of_summable ht0 hs).le⟩
  have hp : HasSum p 1 := by
    rw [← NNReal.hasSum_coe]
    exact hsum
  ⟨fun n ↦ (p n : ℝ≥0∞), ENNReal.hasSum_coe.mpr hp⟩

/-- The probability mass function of the Khinchin family $(X_t)$ associated to `f : ℝ⟦X⟧` at
parameter `t : ℝ` (defined on `[0, R_f)` and at boundary points `t ≥ 0` where $\sum a_n t^n$
converges). For `t = 0` (and outside the convergence domain), it equals `PMF.pure 0`, matching
$X_0 \equiv 0$. -/
noncomputable def khinchinPMF (f : ℝ⟦X⟧) (t : ℝ) : PMF ℕ := by
  classical
  exact if h : InKhinchinClass f ∧ 0 ≤ t ∧ Summable fun n : ℕ ↦ coeff n f * t ^ n then
    khinchinPMFOn f t h.1 h.2.1 h.2.2
  else PMF.pure 0

/-- Pointwise mass formula for `khinchinPMF f t n` at any summable parameter `t ≥ 0` (including
boundary convergence points `t = R_f`). -/
theorem khinchinPMF_apply_of_summable {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht0 : 0 ≤ t) (hs : Summable fun n : ℕ ↦ coeff n f * t ^ n) (n : ℕ) :
    khinchinPMF f t n = ENNReal.ofReal (coeff n f * t ^ n / f.evalAt t) := by
  classical
  rw [khinchinPMF, dite_eq_left ⟨hf, ht0, hs⟩]
  have hnn : 0 ≤ coeff n f * t ^ n / f.evalAt t :=
    div_nonneg (mul_nonneg (hf.hasNonnegCoeffs.coeff_nonneg n) (pow_nonneg ht0 n))
      (hf.evalAt_pos_of_summable ht0 hs).le
  exact (ENNReal.ofReal_coe_nnreal (p := ⟨coeff n f * t ^ n / f.evalAt t, hnn⟩)).symm

/-- Pointwise mass formula for `khinchinPMF f t n` on `[0, R_f)`. -/
@[simp, grind =]
theorem khinchinPMF_apply {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < f.radius) (n : ℕ) :
    khinchinPMF f t n = ENNReal.ofReal (coeff n f * t ^ n / f.evalAt t) :=
  khinchinPMF_apply_of_summable hf ht0 (hf.summable_of_lt_radius ht0 ht) n

/-- At `t = 0`, `khinchinPMF f 0 = PMF.pure 0`, matching $X_0 \equiv 0$. -/
@[simp, grind =]
theorem khinchinPMF_zero (f : ℝ⟦X⟧) : khinchinPMF f 0 = PMF.pure 0 := by
  classical
  by_cases hf : InKhinchinClass f
  · have hlt : ENNReal.ofReal (0 : ℝ) < f.radius := by simpa using hf.radius_pos
    ext n
    rw [khinchinPMF_apply hf le_rfl hlt n]
    cases n with
    | zero =>
      have h0 : constantCoeff f ≠ 0 := by simpa using hf.coeff_zero_pos.ne'
      simp [h0]
    | succ k => simp
  · rw [khinchinPMF, dite_eq_right (fun h ↦ hf h.1)]

/-- The probability law on `ℕ` of the Khinchin random variable $X_t$ associated to `f` at
parameter `t`. -/
noncomputable def khinchinLaw (f : ℝ⟦X⟧) (t : ℝ) : Measure ℕ :=
  (khinchinPMF f t).toMeasure

/-- Unfolding formula for `khinchinLaw`. -/
theorem khinchinLaw_def (f : ℝ⟦X⟧) (t : ℝ) :
    khinchinLaw f t = (khinchinPMF f t).toMeasure := by
  rw [khinchinLaw]

/-- `khinchinLaw f t` is always a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureKhinchinLaw (f : ℝ⟦X⟧) (t : ℝ) :
    IsProbabilityMeasure (khinchinLaw f t) := by
  rw [khinchinLaw_def]
  exact PMF.toMeasure.isProbabilityMeasure _

/-- `ℝ≥0∞`-valued singleton probability `P(X_t = n)` at any summable parameter `t ≥ 0`. -/
theorem khinchinLaw_singleton_of_summable {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht0 : 0 ≤ t) (hs : Summable fun n : ℕ ↦ coeff n f * t ^ n) (n : ℕ) :
    khinchinLaw f t {n} = ENNReal.ofReal (coeff n f * t ^ n / f.evalAt t) := by
  rw [khinchinLaw_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n),
    khinchinPMF_apply_of_summable hf ht0 hs n]

/-- `ℝ≥0∞`-valued singleton probability `P(X_t = n)` on `[0, R_f)`. -/
@[simp, grind =]
theorem khinchinLaw_singleton {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < f.radius) (n : ℕ) :
    khinchinLaw f t {n} = ENNReal.ofReal (coeff n f * t ^ n / f.evalAt t) :=
  khinchinLaw_singleton_of_summable hf ht0 (hf.summable_of_lt_radius ht0 ht) n

/-- Real-valued singleton probability `P(X_t = n) = a_n t^n / f(t)` at any summable parameter
`t ≥ 0`. -/
theorem khinchinLaw_real_singleton_of_summable {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht0 : 0 ≤ t) (hs : Summable fun n : ℕ ↦ coeff n f * t ^ n) (n : ℕ) :
    (khinchinLaw f t).real {n} = coeff n f * t ^ n / f.evalAt t := by
  rw [Measure.real, khinchinLaw_singleton_of_summable hf ht0 hs n, ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg (hf.hasNonnegCoeffs.coeff_nonneg n) (pow_nonneg ht0 n))
    (hf.evalAt_pos_of_summable ht0 hs).le

/-- Real-valued singleton probability `P(X_t = n) = a_n t^n / f(t)` on `[0, R_f)`. -/
@[simp, grind =]
theorem khinchinLaw_real_singleton {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < f.radius) (n : ℕ) :
    (khinchinLaw f t).real {n} = coeff n f * t ^ n / f.evalAt t :=
  khinchinLaw_real_singleton_of_summable hf ht0 (hf.summable_of_lt_radius ht0 ht) n

/-- At `t = 0`, `khinchinLaw f 0 = Measure.dirac 0` ($X_0 \equiv 0$). -/
@[simp, grind =]
theorem khinchinLaw_zero (f : ℝ⟦X⟧) : khinchinLaw f 0 = Measure.dirac 0 := by
  rw [khinchinLaw_def, khinchinPMF_zero, PMF.toMeasure_pure]

/-- For `t ∈ (0, R_f)`, no singleton carries mass `1` (`X_t` is non-degenerate). -/
theorem khinchinLaw_singleton_lt_one {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht0 : 0 < t) (ht : ENNReal.ofReal t < f.radius) (j : ℕ) :
    khinchinLaw f t {j} < 1 := by
  have hreal_lt : (khinchinLaw f t).real {j} < 1 := by
    rw [khinchinLaw_real_singleton hf ht0.le ht j]
    have hfpos : 0 < f.evalAt t := hf.evalAt_pos ht0.le ht
    rw [div_lt_one hfpos]
    have htabs : ENNReal.ofReal |t| < f.radius := by rwa [abs_of_pos ht0]
    have hsum := hf.hasSum_evalAt_real htabs
    obtain ⟨n, hn1, hnpos⟩ := hf.exists_pos_coeff_pos
    rcases eq_or_ne j 0 with rfl | hj
    · have h0n : (0 : ℕ) ≠ n := by omega
      have hpair : (∑ k ∈ ({0, n} : Finset ℕ), coeff k f * t ^ k) ≤ f.evalAt t :=
        (hsum.summable.sum_le_tsum ({0, n} : Finset ℕ) fun k _ ↦
          mul_nonneg (hf.hasNonnegCoeffs.coeff_nonneg k) (pow_nonneg ht0.le k)).trans_eq
          hsum.tsum_eq
      rw [Finset.sum_pair h0n] at hpair
      have hterm : 0 < coeff n f * t ^ n := mul_pos hnpos (pow_pos ht0 n)
      linarith
    · have h0j : (0 : ℕ) ≠ j := hj.symm
      have hpair : (∑ k ∈ ({0, j} : Finset ℕ), coeff k f * t ^ k) ≤ f.evalAt t :=
        (hsum.summable.sum_le_tsum ({0, j} : Finset ℕ) fun k _ ↦
          mul_nonneg (hf.hasNonnegCoeffs.coeff_nonneg k) (pow_nonneg ht0.le k)).trans_eq
          hsum.tsum_eq
      rw [Finset.sum_pair h0j] at hpair
      have h0 : 0 < coeff 0 f * t ^ 0 := by simpa using hf.coeff_zero_pos
      linarith
  have h1 : ENNReal.ofReal ((khinchinLaw f t).real {j}) < ENNReal.ofReal 1 :=
    (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hreal_lt
  rw [ENNReal.ofReal_one, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
  exact h1

/-- For `t ∈ (0, R_f)`, `khinchinLaw f t ≠ Measure.dirac j` for all `j : ℕ`. -/
theorem khinchinLaw_ne_dirac {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht0 : 0 < t) (ht : ENNReal.ofReal t < f.radius) (j : ℕ) :
    khinchinLaw f t ≠ Measure.dirac j := by
  intro heq
  have hlt := khinchinLaw_singleton_lt_one hf ht0 ht j
  rw [heq, Measure.dirac_apply_of_mem (Set.mem_singleton j)] at hlt
  exact lt_irrefl 1 hlt

/-- Probability generating function of `khinchinLaw f t`: for `t ∈ [0, R_f)` and `|tz| < R_f`,
$G_{X_t}(z) = f(t z) / f(t)$. -/
theorem pgf_khinchinLaw {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < f.radius) {z : ℝ}
    (hz : ENNReal.ofReal |t * z| < f.radius) :
    TauCeti.Probability.pgf id (khinchinLaw f t) z = f.evalAt (t * z) / f.evalAt t := by
  have hhas : HasSum (fun n : ℕ ↦ (khinchinLaw f t).real {n} * z ^ n)
      (f.evalAt (t * z) / f.evalAt t) := by
    have hbase := (hf.hasSum_evalAt_real hz).div_const (f.evalAt t)
    refine hbase.congr_fun fun n ↦ ?_
    rw [khinchinLaw_real_singleton hf ht0 ht n, mul_pow]
    ring
  have hint : Integrable (fun n : ℕ ↦ z ^ n) (khinchinLaw f t) := by
    rw [← Measure.sum_smul_dirac (khinchinLaw f t)]
    refine integrable_sum_dirac (fun k ↦ measure_ne_top _ _) ?_
    have hsumm : Summable (fun n : ℕ ↦ ‖coeff n f * (t * z) ^ n / f.evalAt t‖) := by
      obtain ⟨R₀, htz, _, hdisc⟩ := hf.exists_onOpenDisc_gt hz
      have hnorm : ‖t * z‖ < R₀ := by rwa [Real.norm_eq_abs]
      have hsm := (hdisc.summable_norm_smul_pow hnorm).mul_right ‖f.evalAt t‖⁻¹
      refine hsm.congr fun n ↦ ?_
      rw [smul_eq_mul, norm_div, div_eq_mul_inv]
    refine hsumm.congr fun n ↦ ?_
    have hreal : (khinchinLaw f t).real {n} = coeff n f * t ^ n / f.evalAt t :=
      khinchinLaw_real_singleton hf ht0 ht n
    change _ = (khinchinLaw f t).real {n} * ‖z ^ n‖
    rw [hreal, norm_div, norm_mul, norm_pow, norm_mul, norm_pow,
      Real.norm_of_nonneg (hf.hasNonnegCoeffs.coeff_nonneg n),
      Real.norm_of_nonneg ht0,
      Real.norm_of_nonneg (hf.evalAt_pos ht0 ht).le]
    ring
  rw [← (TauCeti.Probability.hasSum_pgf_of_integrable (khinchinLaw f t) hint).tsum_eq]
  exact hhas.tsum_eq

/-- For `|z| ≤ 1` and `t ∈ [0, R_f)`, $G_{X_t}(z) = f(tz) / f(t)$. -/
theorem pgf_khinchinLaw_of_abs_le_one {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < f.radius) {z : ℝ} (hz : |z| ≤ 1) :
    TauCeti.Probability.pgf id (khinchinLaw f t) z = f.evalAt (t * z) / f.evalAt t := by
  have htz : ENNReal.ofReal |t * z| < f.radius := by
    have hle : |t * z| ≤ t := by
      rw [abs_mul, abs_of_nonneg ht0]
      exact mul_le_of_le_one_right ht0 hz
    exact (ENNReal.ofReal_le_ofReal hle).trans_lt ht
  exact pgf_khinchinLaw hf ht0 ht htz

/-- `Nat.cast` is integrable against `khinchinLaw f t` for every `t ∈ [0, R_f)`. -/
theorem integrable_natCast_khinchinLaw {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < f.radius) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (khinchinLaw f t) := by
  obtain ⟨R₀, htR₀, _, hdisc⟩ := hf.exists_onOpenDisc_gt ht
  have htabs : |t| < R₀ := by rwa [abs_of_nonneg ht0]
  have hsum := (hdisc.hasSum_mul_evalAt_derivative htabs).div_const (f.evalAt t)
  rw [← Measure.sum_smul_dirac (khinchinLaw f t)]
  refine integrable_sum_dirac (fun k ↦ measure_ne_top _ _) ?_
  refine hsum.summable.congr fun k ↦ ?_
  have hreal : (khinchinLaw f t).real {k} = coeff k f * t ^ k / f.evalAt t :=
    khinchinLaw_real_singleton hf ht0 ht k
  change _ = (khinchinLaw f t).real {k} * ‖(k : ℝ)‖
  rw [hreal, Real.norm_of_nonneg (Nat.cast_nonneg k)]
  ring

/-- `fun k : ℕ ↦ (k : ℝ) ^ 2` is integrable against `khinchinLaw f t` for every `t ∈ [0, R_f)`. -/
theorem integrable_sq_khinchinLaw {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < f.radius) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (khinchinLaw f t) := by
  obtain ⟨R₀, htR₀, _, hdisc⟩ := hf.exists_onOpenDisc_gt ht
  have htabs : |t| < R₀ := by rwa [abs_of_nonneg ht0]
  have hsum := (hdisc.hasSum_sq_mul_evalAt_derivative htabs).div_const (f.evalAt t)
  rw [← Measure.sum_smul_dirac (khinchinLaw f t)]
  refine integrable_sum_dirac (fun k ↦ measure_ne_top _ _) ?_
  refine hsum.summable.congr fun k ↦ ?_
  have hreal : (khinchinLaw f t).real {k} = coeff k f * t ^ k / f.evalAt t :=
    khinchinLaw_real_singleton hf ht0 ht k
  change _ = (khinchinLaw f t).real {k} * ‖(k : ℝ) ^ 2‖
  rw [hreal, Real.norm_of_nonneg (sq_nonneg (k : ℝ))]
  ring

/-- `khinchinLaw f t` has finite offspring mean on `[0, R_f)`. -/
theorem hasFiniteOffspringMean_khinchinLaw {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < f.radius) :
    HasFiniteOffspringMean (khinchinLaw f t) :=
  ⟨inferInstance, integrable_natCast_khinchinLaw hf ht0 ht⟩

/-- Mean identity from Eq. (2.1): $\mathbf{E}[X_t] = m_f(t) = t f'(t) / f(t)$ on `[0, R_f)`. -/
theorem offspringMean_khinchinLaw {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < f.radius) :
    offspringMean (khinchinLaw f t) = f.tiltedMean t := by
  obtain ⟨R₀, htR₀, _, hdisc⟩ := hf.exists_onOpenDisc_gt ht
  have htabs : |t| < R₀ := by rwa [abs_of_nonneg ht0]
  have hint := integrable_natCast_khinchinLaw hf ht0 ht
  rw [offspringMean_def, integral_countable hint]
  have hsum := (hdisc.hasSum_mul_evalAt_derivative htabs).div_const (f.evalAt t)
  have heq : (∑' k : ℕ, (khinchinLaw f t).real {k} • (k : ℝ)) =
      t * (d⁄dX f).evalAt t / f.evalAt t := by
    rw [← hsum.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [smul_eq_mul, khinchinLaw_real_singleton hf ht0 ht k]
    ring
  rw [heq, tiltedMean_def]

/-- Variance identity from Eq. (2.1): $\mathbf{V}(X_t) = \sigma_f^2(t)$ on `[0, R_f)`. -/
theorem variance_khinchinLaw {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < f.radius) :
    variance (Nat.cast : ℕ → ℝ) (khinchinLaw f t) = f.tiltedVar t := by
  obtain ⟨R₀, htR₀, _, hdisc⟩ := hf.exists_onOpenDisc_gt ht
  have htabs : |t| < R₀ := by rwa [abs_of_nonneg ht0]
  have hmemLp : MemLp (Nat.cast : ℕ → ℝ) 2 (khinchinLaw f t) :=
    (memLp_two_iff_integrable_sq measurable_from_top.aestronglyMeasurable).mpr
      (integrable_sq_khinchinLaw hf ht0 ht)
  rw [variance_eq_sub hmemLp]
  have hint2 := integrable_sq_khinchinLaw hf ht0 ht
  have h2eq : (khinchinLaw f t)[(Nat.cast : ℕ → ℝ) ^ 2] =
      (t ^ 2 * (d⁄dX (d⁄dX f)).evalAt t + t * (d⁄dX f).evalAt t) / f.evalAt t := by
    change (∫ k : ℕ, (k : ℝ) ^ 2 ∂(khinchinLaw f t)) = _
    rw [integral_countable hint2]
    have hsum := (hdisc.hasSum_sq_mul_evalAt_derivative htabs).div_const (f.evalAt t)
    rw [← hsum.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [smul_eq_mul, khinchinLaw_real_singleton hf ht0 ht k]
    ring
  have h1eq : (khinchinLaw f t)[(Nat.cast : ℕ → ℝ)] = f.tiltedMean t := by
    change ∫ k : ℕ, (k : ℝ) ∂(khinchinLaw f t) = _
    rw [← offspringMean_def, offspringMean_khinchinLaw hf ht0 ht]
  rw [h2eq, h1eq, tiltedVar_def]

/-- Strict positivity of the variance $\mathbf{V}(X_t) > 0$ for $t \in (0, R_f)$. -/
theorem variance_khinchinLaw_pos {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {t : ℝ}
    (ht0 : 0 < t) (ht : ENNReal.ofReal t < f.radius) :
    0 < variance (Nat.cast : ℕ → ℝ) (khinchinLaw f t) := by
  rw [variance_khinchinLaw hf ht0.le ht]
  exact hf.tiltedVar_pos ht0 ht

/-- Canonical carrier bridge from `InKhinchinClass f` to `PowerSeries.IsKhinchin f R` on any
positive radius bound `0 < R` with `ENNReal.ofReal R ≤ f.radius`. -/
theorem InKhinchinClass.isKhinchin {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {R : ℝ}
    (hR0 : 0 < R) (hR : ENNReal.ofReal R ≤ f.radius) : PowerSeries.IsKhinchin f R where
  radius_pos := hR0
  onOpenDisc := hf.onOpenDisc_of_le_radius hR
  coeff_zero_pos := hf.coeff_zero_pos
  hasTwoPosCoeffs := hf.hasTwoPosCoeffs

/-- Equivalence between `InKhinchinClass f` and existence of a radius bound `R : ℝ` with
`PowerSeries.IsKhinchin f R`. -/
theorem inKhinchinClass_iff_exists_isKhinchin (f : ℝ⟦X⟧) :
    InKhinchinClass f ↔ ∃ R : ℝ, PowerSeries.IsKhinchin f R := by
  refine ⟨fun hf ↦ ?_, fun ⟨R, hK⟩ ↦ ?_⟩
  · have h0 : ENNReal.ofReal (0 : ℝ) < f.radius := by simpa using hf.radius_pos
    obtain ⟨R, hR0, hR, _⟩ := hf.exists_onOpenDisc_gt h0
    exact ⟨R, hf.isKhinchin hR0 hR⟩
  · obtain ⟨hR0, hdisc, hnn, h0, n, hn, hcn⟩ := PowerSeries.isKhinchin_iff.mp hK
    have hhalf0 : 0 < R / 2 := half_pos hR0
    have hrad : 0 < f.radius :=
      (eNorm_pos.mpr hhalf0.ne').trans_le
        (le_radius_of_isRestricted (onOpenDisc_iff.mp hdisc (R / 2) hhalf0 (half_lt_self hR0)))
    exact ⟨hnn, hrad, h0, n, hn, hcn⟩

/-- Bridge identifying `khinchinPMF f t` with `PowerSeries.khinchinPMF f R t` on `[0, R)`. -/
theorem khinchinPMF_eq_powerSeries_khinchinPMF {f : ℝ⟦X⟧} (hf : InKhinchinClass f) {R t : ℝ}
    (hR0 : 0 < R) (hR : ENNReal.ofReal R ≤ f.radius) (ht : t ∈ Set.Ico 0 R) :
    khinchinPMF f t = PowerSeries.khinchinPMF f R t := by
  have hK : PowerSeries.IsKhinchin f R := hf.isKhinchin hR0 hR
  have htR : ENNReal.ofReal t < f.radius :=
    ((ENNReal.ofReal_lt_ofReal_iff hR0).mpr ht.2).trans_le hR
  ext n
  rw [khinchinPMF_apply hf ht.1 htR n, PowerSeries.khinchinPMF_apply hK ht n]

/-- Bridge identifying the Borel pushforward of `khinchinLaw f t` along `Nat.cast : ℕ → ℝ` with
`PowerSeries.khinchinMeasure f R t` on `[0, R)`. -/
theorem khinchinLaw_map_natCast_eq_khinchinMeasure {f : ℝ⟦X⟧} (hf : InKhinchinClass f)
    {R t : ℝ} (hR0 : 0 < R) (hR : ENNReal.ofReal R ≤ f.radius) (ht : t ∈ Set.Ico 0 R) :
    (khinchinLaw f t).map (Nat.cast : ℕ → ℝ) = PowerSeries.khinchinMeasure f R t := by
  rw [khinchinLaw_def, PowerSeries.khinchinMeasure_def,
    khinchinPMF_eq_powerSeries_khinchinPMF hf hR0 hR ht]

end KhinchinFamily

/-! ### Section 2.2: The Classes $\mathcal{K}^\star$ and $\mathcal{K}_s$ -/

section ClassKStar

/-- The limiting mean $M_f := \lim_{t \uparrow R_f} m_f(t) \in [-\infty, +\infty]$ of a power series
`f : ℝ⟦X⟧`, defined as the supremum of `(f.tiltedMean t : EReal)` over `t ∈ (0, R_f)`. -/
noncomputable def limTiltedMean (f : ℝ⟦X⟧) : EReal :=
  ⨆ (t : ℝ) (_ : 0 < t ∧ ENNReal.ofReal t < f.radius), (f.tiltedMean t : EReal)

/-- Unfolding formula for `limTiltedMean`. -/
theorem limTiltedMean_def (f : ℝ⟦X⟧) :
    limTiltedMean f =
      ⨆ (t : ℝ) (_ : 0 < t ∧ ENNReal.ofReal t < f.radius), (f.tiltedMean t : EReal) := by
  rw [limTiltedMean]

/-- For `f ∈ K`, `m_f(t)` converges in `EReal` to `limTiltedMean f` as `t ↑ R_f`. -/
theorem InKhinchinClass.tendsto_tiltedMean_nhdsLT {f : ℝ⟦X⟧} (hf : InKhinchinClass f) :
    Tendsto (fun t : ℝ ↦ (f.tiltedMean t : EReal)) (nhdsLT f.radius) (𝓝 (limTiltedMean f)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [limTiltedMean_def] at ha
    obtain ⟨t₀, ht₀⟩ := lt_iSup_iff.mp ha
    obtain ⟨ht₀_mem, ha_t₀⟩ := lt_iSup_iff.mp ht₀
    have hev_lt : ∀ᶠ t in nhdsLT f.radius, t₀ < t := by
      rcases eq_or_ne f.radius ⊤ with htop | hfin
      · rw [htop, nhdsLT_top]
        exact eventually_gt_atTop t₀
      · have hpos : 0 < f.radius.toReal :=
          ENNReal.toReal_pos ((zero_le.trans_lt ht₀_mem.2).ne') hfin
        have ht₀_lt : t₀ < f.radius.toReal := by
          rw [← ENNReal.ofReal_lt_ofReal_iff hpos, ENNReal.ofReal_toReal hfin]
          exact ht₀_mem.2
        rw [← ENNReal.ofReal_toReal hfin, nhdsLT_ofReal hpos]
        filter_upwards [Ioo_mem_nhdsLT ht₀_lt] with t ht
        exact ht.1
    filter_upwards [hev_lt, eventually_lt_radius_of_le (le_refl f.radius)] with t htt₀ htmem
    have hm : f.tiltedMean t₀ < f.tiltedMean t :=
      hf.strictMonoOn_tiltedMean ⟨ht₀_mem.1.le, ht₀_mem.2⟩ ⟨htmem.1.le, htmem.2⟩ htt₀
    exact ha_t₀.trans (EReal.coe_lt_coe_iff.mpr hm)
  · filter_upwards [eventually_lt_radius_of_le (le_refl f.radius)] with t htmem
    have hle : (f.tiltedMean t : EReal) ≤ limTiltedMean f := by
      rw [limTiltedMean_def]
      exact le_iSup₂ (f := fun s (_ : 0 < s ∧ ENNReal.ofReal s < f.radius) ↦
        (f.tiltedMean s : EReal)) t htmem
    exact hle.trans_lt hb

/-- The subclass $\mathcal{K}^\star \subseteq \mathcal{K}$ of power series satisfying
$M_f = \lim_{t \uparrow R_f} m_f(t) > 1$. -/
def InKhinchinStarClass (f : ℝ⟦X⟧) : Prop :=
  InKhinchinClass f ∧ (1 : EReal) < limTiltedMean f

/-- Unfolding formula for `InKhinchinStarClass`. -/
theorem inKhinchinStarClass_def (f : ℝ⟦X⟧) :
    InKhinchinStarClass f ↔ InKhinchinClass f ∧ (1 : EReal) < limTiltedMean f :=
  Iff.rfl

/-- `InKhinchinClass` projection from `InKhinchinStarClass`. -/
theorem InKhinchinStarClass.inKhinchinClass {f : ℝ⟦X⟧} (hf : InKhinchinStarClass f) :
    InKhinchinClass f :=
  hf.1

/-- `1 < limTiltedMean f` projection from `InKhinchinStarClass`. -/
theorem InKhinchinStarClass.one_lt_limTiltedMean {f : ℝ⟦X⟧} (hf : InKhinchinStarClass f) :
    (1 : EReal) < limTiltedMean f :=
  hf.2

/-- Characterization of $\mathcal{K}^\star$ by existence and uniqueness of the apex
$\tau \in (0, R_f)$ with $m_f(\tau) = 1$. -/
theorem inKhinchinStarClass_iff_existsUnique_apex (f : ℝ⟦X⟧) :
    InKhinchinStarClass f ↔
      InKhinchinClass f ∧ ∃! τ : ℝ, 0 < τ ∧ ENNReal.ofReal τ < f.radius ∧ f.tiltedMean τ = 1 := by
  refine ⟨fun ⟨hf, hgt⟩ ↦ ⟨hf, ?_⟩, fun ⟨hf, huniq⟩ ↦ ⟨hf, ?_⟩⟩
  · rw [limTiltedMean_def] at hgt
    obtain ⟨t₁, ht₁⟩ := lt_iSup_iff.mp hgt
    obtain ⟨⟨ht₁0, ht₁R⟩, h1t₁⟩ := lt_iSup_iff.mp ht₁
    have h1_lt : (1 : ℝ) < f.tiltedMean t₁ := EReal.coe_lt_coe_iff.mp h1t₁
    obtain ⟨R₀, ht₁R₀, _, hdisc⟩ := hf.exists_onOpenDisc_gt ht₁R
    have hcont : ContinuousOn f.tiltedMean (Set.Icc 0 t₁) := by
      intro x hx
      have hxabs : |x| < R₀ := by
        rw [abs_of_nonneg hx.1]
        exact lt_of_le_of_lt hx.2 ht₁R₀
      have hfx : 0 < f.evalAt x := by
        have hxR : ENNReal.ofReal x < f.radius :=
          (ENNReal.ofReal_le_ofReal hx.2).trans_lt ht₁R
        exact hf.evalAt_pos hx.1 hxR
      have h1 : ContinuousAt (fun y ↦ y * (d⁄dX f).evalAt y) x :=
        continuousAt_id.mul (hdisc.derivative.hasDerivAt_evalAt hxabs).continuousAt
      have h2 : ContinuousAt f.evalAt x := (hdisc.hasDerivAt_evalAt hxabs).continuousAt
      have hfun : f.tiltedMean = fun y ↦ y * (d⁄dX f).evalAt y / f.evalAt y := by
        ext y
        rw [tiltedMean_def]
      rw [hfun]
      exact (h1.div h2 hfx.ne').continuousWithinAt
    have hivt : (1 : ℝ) ∈ Set.Icc (f.tiltedMean 0) (f.tiltedMean t₁) := by
      rw [tiltedMean_zero_right]
      exact ⟨zero_le_one, h1_lt.le⟩
    obtain ⟨τ, hτ_mem, hτ_eq⟩ := intermediate_value_Icc ht₁0.le hcont hivt
    have hτ0 : 0 < τ := by
      rcases hτ_mem.1.eq_or_lt with rfl | hpos
      · simp at hτ_eq
      · exact hpos
    have hτR : ENNReal.ofReal τ < f.radius :=
      (ENNReal.ofReal_le_ofReal hτ_mem.2).trans_lt ht₁R
    refine ⟨τ, ⟨hτ0, hτR, hτ_eq⟩, fun τ' ⟨hτ'0, hτ'R, hτ'eq⟩ ↦ ?_⟩
    exact hf.strictMonoOn_tiltedMean.injOn ⟨hτ'0.le, hτ'R⟩ ⟨hτ0.le, hτR⟩ (hτ'eq.trans hτ_eq.symm)
  · obtain ⟨τ, ⟨hτ0, hτR, hτ_eq⟩, _⟩ := huniq
    obtain ⟨R₀, hτR₀, hR₀, _⟩ := hf.exists_onOpenDisc_gt hτR
    set s : ℝ := (τ + R₀) / 2
    have hτs : τ < s := by dsimp only [s]; linarith
    have hs0 : 0 < s := hτ0.trans hτs
    have hsR₀ : s < R₀ := by dsimp only [s]; linarith
    have hsR : ENNReal.ofReal s < f.radius :=
      ((ENNReal.ofReal_lt_ofReal_iff (hs0.trans hsR₀)).mpr hsR₀).trans_le hR₀
    have hms : 1 < f.tiltedMean s := by
      rw [← hτ_eq]
      exact hf.strictMonoOn_tiltedMean ⟨hτ0.le, hτR⟩ ⟨hs0.le, hsR⟩ hτs
    rw [limTiltedMean_def]
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hms) ?_
    exact le_iSup₂ (f := fun r (_ : 0 < r ∧ ENNReal.ofReal r < f.radius) ↦
      (f.tiltedMean r : EReal)) s ⟨hs0, hsR⟩

/-- Noncomputable apex $\tau \in (0, R_f)$ of a power series `f ∈ K^\star` (characterized by
$m_f(\tau) = 1$, and defaulted to `0` off $\mathcal{K}^\star$). -/
noncomputable def apex (f : ℝ⟦X⟧) : ℝ := by
  classical
  exact if h : InKhinchinStarClass f then
    Classical.choose ((inKhinchinStarClass_iff_existsUnique_apex f).mp h).2
  else 0

private lemma apex_spec {f : ℝ⟦X⟧} (hf : InKhinchinStarClass f) :
    (0 < apex f ∧ ENNReal.ofReal (apex f) < f.radius ∧ f.tiltedMean (apex f) = 1) ∧
      ∀ τ' : ℝ, 0 < τ' ∧ ENNReal.ofReal τ' < f.radius ∧ f.tiltedMean τ' = 1 → τ' = apex f := by
  classical
  have hex := ((inKhinchinStarClass_iff_existsUnique_apex f).mp hf).2
  have hdef : apex f = Classical.choose hex := by rw [apex, dite_eq_left hf]
  rw [hdef]
  exact Classical.choose_spec hex

/-- Positivity of the apex `0 < apex f` for `f ∈ K^\star`. -/
theorem apex_pos {f : ℝ⟦X⟧} (hf : InKhinchinStarClass f) : 0 < apex f :=
  (apex_spec hf).1.1

/-- The apex lies strictly inside the radius of convergence:
`ENNReal.ofReal (apex f) < f.radius`. -/
theorem ofReal_apex_lt_radius {f : ℝ⟦X⟧} (hf : InKhinchinStarClass f) :
    ENNReal.ofReal (apex f) < f.radius :=
  (apex_spec hf).1.2.1

/-- Defining tilted-mean equation $m_f(\tau) = 1$ at `τ = apex f`. -/
theorem tiltedMean_apex {f : ℝ⟦X⟧} (hf : InKhinchinStarClass f) :
    f.tiltedMean (apex f) = 1 :=
  (apex_spec hf).1.2.2

/-- Equivalent derivative identity $\tau f'(\tau) = f(\tau)$ at `τ = apex f`. -/
theorem apex_mul_deriv_evalAt_eq {f : ℝ⟦X⟧} (hf : InKhinchinStarClass f) :
    apex f * (d⁄dX f).evalAt (apex f) = f.evalAt (apex f) := by
  have hm := tiltedMean_apex hf
  rw [tiltedMean_def] at hm
  exact (div_eq_one_iff_eq (hf.inKhinchinClass.evalAt_pos (apex_pos hf).le
    (ofReal_apex_lt_radius hf)).ne').mp hm

/-- Uniqueness of the apex for `f ∈ K^\star`. -/
theorem eq_apex_of_tiltedMean_eq {f : ℝ⟦X⟧} (hf : InKhinchinStarClass f) {τ : ℝ}
    (hτ0 : 0 < τ) (hτR : ENNReal.ofReal τ < f.radius) (hmean : f.tiltedMean τ = 1) :
    τ = apex f :=
  (apex_spec hf).2 τ ⟨hτ0, hτR, hmean⟩

/-- A power series in $\mathcal{K}^\star$ cannot be a polynomial of degree `1`: it has a positive
coefficient in some degree `n ≥ 2`. -/
theorem not_deg_one_of_inKhinchinStarClass {f : ℝ⟦X⟧} (hf : InKhinchinStarClass f) :
    ∃ n : ℕ, 2 ≤ n ∧ 0 < coeff n f := by
  by_contra hnot
  push Not at hnot
  have hzero : ∀ n ≥ 2, coeff n f = 0 := fun n hn ↦
    le_antisymm (hnot n hn) (hf.inKhinchinClass.hasNonnegCoeffs.coeff_nonneg n)
  obtain ⟨m, hm1, hmpos⟩ := hf.inKhinchinClass.exists_pos_coeff_pos
  have h1pos : 0 < coeff 1 f := by
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · exact hmpos
    · exact absurd (hzero m hm2) hmpos.ne'
  have hlt := tiltedMean_lt_one_of_deg_eq_one hf.inKhinchinClass.coeff_zero_pos h1pos hzero
    (apex_pos hf).le
  linarith [tiltedMean_apex hf]

/-- At the apex $\tau$ of $f \in \mathcal{K}^\star$, the formal second derivative satisfies
$f''(\tau) > 0$. -/
theorem deriv_deriv_evalAt_apex_pos {f : ℝ⟦X⟧} (hf : InKhinchinStarClass f) :
    0 < (d⁄dX (d⁄dX f)).evalAt (apex f) := by
  have hk := hf.inKhinchinClass
  obtain ⟨R₀, hτR₀, _, hdisc⟩ := hk.exists_onOpenDisc_gt (ofReal_apex_lt_radius hf)
  obtain ⟨n, hn2, hnpos⟩ := not_deg_one_of_inKhinchinStarClass hf
  have hnn : HasNonnegCoeffs f := hk.hasNonnegCoeffs
  have hdd_nn : HasNonnegCoeffs (d⁄dX (d⁄dX f)) := inferInstance
  have hterm : 0 < coeff (n - 2) (d⁄dX (d⁄dX f)) * (apex f) ^ (n - 2) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn2
    rw [show k + 2 - 2 = k by omega, coeff_derivative, coeff_derivative]
    have hτ0 := apex_pos hf
    push_cast
    positivity
  exact hterm.trans_le (coeff_mul_pow_le_evalAt hdisc.derivative.derivative (apex_pos hf).le
    hτR₀ (n - 2))

/-- Analytic second derivative $\frac{d^2}{dt^2} f(t)\big|_{t=\tau} > 0$ at the apex. -/
theorem iteratedDeriv_two_evalAt_apex_pos {f : ℝ⟦X⟧} (hf : InKhinchinStarClass f) :
    0 < deriv (deriv f.evalAt) (apex f) := by
  obtain ⟨R₀, hτR₀, _, hdisc⟩ := hf.inKhinchinClass.exists_onOpenDisc_gt (ofReal_apex_lt_radius hf)
  have hball : Metric.ball (0 : ℝ) R₀ ∈ 𝓝 (apex f) :=
    Metric.isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (apex_pos hf)]
      exact hτR₀)
  have hfeq : deriv f.evalAt =ᶠ[𝓝 (apex f)] (d⁄dX f).evalAt := by
    filter_upwards [hball] with x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    exact (hdisc.hasDerivAt_evalAt hx).deriv
  have hτabs : |apex f| < R₀ := by rwa [abs_of_pos (apex_pos hf)]
  rw [hfeq.deriv_eq, (hdisc.derivative.hasDerivAt_evalAt hτabs).deriv]
  exact deriv_deriv_evalAt_apex_pos hf

/-- For $f \in \mathcal{K} \setminus \mathcal{K}^\star$, $m_f(t) < 1$ for all $t \in [0, R_f)$. -/
theorem tiltedMean_lt_one_of_not_inKhinchinStarClass {f : ℝ⟦X⟧} (hf : InKhinchinClass f)
    (hnot : ¬ InKhinchinStarClass f) {t : ℝ} (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < f.radius) :
    f.tiltedMean t < 1 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  · by_contra hge
    push Not at hge
    obtain ⟨R₀, htR₀, hR₀, _⟩ := hf.exists_onOpenDisc_gt htR
    set s : ℝ := (t + R₀) / 2
    have hts : t < s := by dsimp only [s]; linarith
    have hs0 : 0 < s := ht_pos.trans hts
    have hsR₀ : s < R₀ := by dsimp only [s]; linarith
    have hsR : ENNReal.ofReal s < f.radius :=
      ((ENNReal.ofReal_lt_ofReal_iff (hs0.trans hsR₀)).mpr hsR₀).trans_le hR₀
    have hms : 1 < f.tiltedMean s :=
      hge.trans_lt (hf.strictMonoOn_tiltedMean ⟨ht0, htR⟩ ⟨hs0.le, hsR⟩ hts)
    refine hnot ⟨hf, lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hms) ?_⟩
    rw [limTiltedMean_def]
    exact le_iSup₂ (f := fun r (_ : 0 < r ∧ ENNReal.ofReal r < f.radius) ↦
      (f.tiltedMean r : EReal)) s ⟨hs0, hsR⟩

/-- Shifted Khinchin class $\mathcal{K}_s$: power series $g(z) = z^N f(z)$ with $N \ge 1$
and $f \in \mathcal{K}$. -/
def InKhinchinShiftedClass (g : ℝ⟦X⟧) : Prop :=
  ∃ (N : ℕ) (f : ℝ⟦X⟧), 1 ≤ N ∧ InKhinchinClass f ∧ g = X ^ N * f

/-- Unfolding formula for `InKhinchinShiftedClass`. -/
theorem inKhinchinShiftedClass_def (g : ℝ⟦X⟧) :
    InKhinchinShiftedClass g ↔
      ∃ (N : ℕ) (f : ℝ⟦X⟧), 1 ≤ N ∧ InKhinchinClass f ∧ g = X ^ N * f :=
  Iff.rfl

/-- Shift order $N$ of a power series `g : ℝ⟦X⟧`: the smallest index with nonzero coefficient. -/
noncomputable def shiftOrder (g : ℝ⟦X⟧) : ℕ := by
  classical
  exact sInf {n : ℕ | coeff n g ≠ 0}

/-- Unfolding formula for `shiftOrder`. -/
theorem shiftOrder_def (g : ℝ⟦X⟧) :
    shiftOrder g = sInf {n : ℕ | coeff n g ≠ 0} := by
  classical
  rw [shiftOrder]

/-- Underlying series $f \in \mathcal{K}$ of a shifted power series $g(z) = z^N f(z)$. -/
noncomputable def shiftBase (g : ℝ⟦X⟧) : ℝ⟦X⟧ :=
  PowerSeries.mk fun k : ℕ ↦ coeff (k + shiftOrder g) g

/-- Unfolding formula for `shiftBase`. -/
theorem shiftBase_def (g : ℝ⟦X⟧) :
    shiftBase g = PowerSeries.mk fun k : ℕ ↦ coeff (k + shiftOrder g) g := by
  rw [shiftBase]

private theorem coeff_X_pow_mul_apply (N : ℕ) (f : ℝ⟦X⟧) (n : ℕ) :
    coeff n (X ^ N * f) = if n < N then 0 else coeff (n - N) f := by
  rw [coeff_X_pow_mul']
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl
  · omega

/-- Multiplication by `X ^ N` preserves the radius of convergence over `ℝ`. -/
theorem radius_X_pow_mul (N : ℕ) (f : ℝ⟦X⟧) : (X ^ N * f).radius = f.radius := by
  rw [radius_def, radius_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun r hr ↦ ?_
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have hrpos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
      have hf_res : f.IsRestricted (r : ℝ) := by
        rw [isRestricted_iff'] at hr ⊢
        have hcongr : (fun n : ℕ ↦ ‖coeff n f‖ * (r : ℝ) ^ n) = fun n : ℕ ↦
            (r : ℝ) ^ (-(N : ℤ)) *
              (‖coeff (n + N) (X ^ N * f)‖ * (r : ℝ) ^ (n + N)) := by
          ext n
          rw [coeff_X_pow_mul_apply, ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel, pow_add,
            zpow_neg, zpow_natCast]
          have hr_ne : (r : ℝ) ≠ 0 := hrpos.ne'
          field_simp
        rw [hcongr]
        simpa using (hr.comp (tendsto_add_atTop_nat N)).const_mul ((r : ℝ) ^ (-(N : ℤ)))
      exact le_iSup₂ (f := fun (s : ℝ≥0) (_ : f.IsRestricted s) ↦ (s : ℝ≥0∞)) r hf_res
  · refine iSup₂_le fun r hr ↦ ?_
    have hmul_res : (X ^ N * f).IsRestricted (r : ℝ) := by
      rw [isRestricted_iff'] at hr ⊢
      have hshift : Tendsto (fun n : ℕ ↦ ‖coeff (n + N) (X ^ N * f)‖ * (r : ℝ) ^ (n + N))
          atTop (𝓝 0) := by
        have hcongr : (fun n : ℕ ↦ ‖coeff (n + N) (X ^ N * f)‖ * (r : ℝ) ^ (n + N)) =
            fun n : ℕ ↦ (‖coeff n f‖ * (r : ℝ) ^ n) * (r : ℝ) ^ N := by
          ext n
          rw [coeff_X_pow_mul_apply, ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel, pow_add]
          ring
        rw [hcongr]
        simpa using hr.mul_const ((r : ℝ) ^ N)
      exact (tendsto_add_atTop_iff_nat N).mp hshift
    exact le_iSup_of_le r (le_iSup_of_le hmul_res le_rfl)

/-- Uniqueness of `shiftOrder` and `shiftBase` when `g = X ^ N * f` with `InKhinchinClass f`. -/
theorem shiftOrder_and_shiftBase_eq {g f : ℝ⟦X⟧} {N : ℕ} (hf : InKhinchinClass f)
    (hg : g = X ^ N * f) : shiftOrder g = N ∧ shiftBase g = f := by
  have hord : shiftOrder g = N := by
    rw [shiftOrder_def]
    refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ?_ ?_ ?_
    · refine ⟨N, ?_⟩
      rw [Set.mem_ofPred_eq, hg, coeff_X_pow_mul_apply, ite_eq_right_iff.mpr (by omega),
        Nat.sub_self]
      exact hf.coeff_zero_pos.ne'
    · intro k hk
      by_contra hlt
      push Not at hlt
      exact hk (by simp [hg, coeff_X_pow_mul_apply, hlt])
    · intro w hw
      refine ⟨N, ?_, hw⟩
      rw [Set.mem_ofPred_eq, hg, coeff_X_pow_mul_apply, ite_eq_right_iff.mpr (by omega),
        Nat.sub_self]
      exact hf.coeff_zero_pos.ne'
  refine ⟨hord, ?_⟩
  ext k
  rw [shiftBase_def, coeff_mk, hord, hg, coeff_X_pow_mul_apply, ite_eq_right_iff.mpr (by omega),
    Nat.add_sub_cancel]

/-- Properties of `shiftOrder` and `shiftBase` for `g ∈ K_s`. -/
theorem InKhinchinShiftedClass.shiftBase_spec {g : ℝ⟦X⟧} (hg : InKhinchinShiftedClass g) :
    1 ≤ shiftOrder g ∧ InKhinchinClass (shiftBase g) ∧ g = X ^ shiftOrder g * shiftBase g ∧
      g.radius = (shiftBase g).radius := by
  obtain ⟨N, f, hN, hf, hg_eq⟩ := hg
  obtain ⟨hord, hbase⟩ := shiftOrder_and_shiftBase_eq hf hg_eq
  refine ⟨hord.symm ▸ hN, hbase.symm ▸ hf, ?_, ?_⟩
  · rw [hord, hbase, hg_eq]
  · rw [hbase, hg_eq, radius_X_pow_mul]

/-- Evaluation identity $g(t) = t^N f(t)$ for $g = X^N f \in \mathcal{K}_s$ on `(-R_g, R_g)`. -/
theorem evalAt_eq_pow_mul_shiftBase {g : ℝ⟦X⟧} (hg : InKhinchinShiftedClass g) {t : ℝ}
    (ht : ENNReal.ofReal |t| < g.radius) :
    g.evalAt t = t ^ shiftOrder g * (shiftBase g).evalAt t := by
  obtain ⟨_, hf, heq, hrad⟩ := hg.shiftBase_spec
  obtain ⟨R₀, htR₀, _, hdisc⟩ := hf.exists_onOpenDisc_gt (hrad ▸ ht)
  have hX : (X ^ shiftOrder g : ℝ⟦X⟧).OnOpenDisc R₀ := by
    rw [onOpenDisc_iff]
    intro r _ _
    have hp : ((Polynomial.X ^ shiftOrder g : Polynomial ℝ) : ℝ⟦X⟧).IsRestricted r :=
      TauCeti.PowerSeries.isRestricted_polynomial _
    simpa using hp
  have hnorm : ‖t‖ < R₀ := by rwa [Real.norm_eq_abs]
  conv_lhs => rw [heq]
  rw [PowerSeries.OnOpenDisc.evalAt_mul hX hdisc hnorm]
  have hXval : (X ^ shiftOrder g : ℝ⟦X⟧).evalAt t = t ^ shiftOrder g := by
    rw [evalAt_def]
    refine (tsum_eq_single (shiftOrder g) fun n hn ↦ ?_).trans ?_
    · rw [X_pow_eq, coeff_monomial]
      simp [hn]
    · rw [X_pow_eq, coeff_monomial]
      simp
  rw [hXval]

/-- Shifted Khinchin PMF associated to $g \in \mathcal{K}_s$ at parameter `t`. -/
noncomputable def shiftedKhinchinPMF (g : ℝ⟦X⟧) (t : ℝ) : PMF ℕ :=
  (khinchinPMF (shiftBase g) t).map (· + shiftOrder g)

/-- Unfolding formula for `shiftedKhinchinPMF`. -/
theorem shiftedKhinchinPMF_def (g : ℝ⟦X⟧) (t : ℝ) :
    shiftedKhinchinPMF g t = (khinchinPMF (shiftBase g) t).map (· + shiftOrder g) := by
  rw [shiftedKhinchinPMF]

/-- Probability law on `ℕ` of the shifted Khinchin family $(Y_t)$ associated to
$g \in \mathcal{K}_s$. -/
noncomputable def shiftedKhinchinLaw (g : ℝ⟦X⟧) (t : ℝ) : Measure ℕ :=
  (shiftedKhinchinPMF g t).toMeasure

/-- Unfolding formula for `shiftedKhinchinLaw`. -/
theorem shiftedKhinchinLaw_def (g : ℝ⟦X⟧) (t : ℝ) :
    shiftedKhinchinLaw g t = (shiftedKhinchinPMF g t).toMeasure := by
  rw [shiftedKhinchinLaw]

/-- `shiftedKhinchinLaw g t` is always a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureShiftedKhinchinLaw (g : ℝ⟦X⟧) (t : ℝ) :
    IsProbabilityMeasure (shiftedKhinchinLaw g t) := by
  rw [shiftedKhinchinLaw_def]
  exact PMF.toMeasure.isProbabilityMeasure _

/-- Distributional shift identity $Y_t \overset{d}{=} X_t + N$ (measure pushforward form). -/
@[simp, grind =]
theorem shiftedKhinchinLaw_eq_map_add (g : ℝ⟦X⟧) (t : ℝ) :
    shiftedKhinchinLaw g t = (khinchinLaw (shiftBase g) t).map (· + shiftOrder g) := by
  rw [shiftedKhinchinLaw_def, shiftedKhinchinPMF_def, khinchinLaw_def,
    PMF.toMeasure_map _ (khinchinPMF (shiftBase g) t) (measurable_of_countable _)]

/-- Distributional shift identity $Y_t \overset{d}{=} X_t + N$ for an explicit factorization
$g = z^N f$. -/
theorem shiftedKhinchinLaw_eq_map_add_of_eq {g f : ℝ⟦X⟧} {N : ℕ} (hf : InKhinchinClass f)
    (hg : g = X ^ N * f) (t : ℝ) :
    shiftedKhinchinLaw g t = (khinchinLaw f t).map (· + N) := by
  obtain ⟨hord, hbase⟩ := shiftOrder_and_shiftBase_eq hf hg
  rw [shiftedKhinchinLaw_eq_map_add, hord, hbase]

/-- Distributional shift identity $Y_t \overset{d}{=} X_t + N$ in Borel pushforward form. -/
theorem shiftedKhinchinLaw_equalInDistribution {g f : ℝ⟦X⟧} {N : ℕ} (hf : InKhinchinClass f)
    (hg : g = X ^ N * f) (t : ℝ) :
    EqualInDistribution (shiftedKhinchinLaw g t) (khinchinLaw f t)
      (fun n : ℕ ↦ (n : ℝ)) (fun k : ℕ ↦ ((k + N : ℕ) : ℝ)) := by
  refine equalInDistribution_natCast_of_map_eq measurable_id (measurable_of_countable _) ?_
  change Measure.map id (shiftedKhinchinLaw g t) = _
  rw [Measure.map_id, shiftedKhinchinLaw_eq_map_add_of_eq hf hg t]

/-- At $t = 0$, $Y_0 \equiv N = \mathrm{shiftOrder}\; g$. -/
theorem shiftedKhinchinLaw_zero (g : ℝ⟦X⟧) :
    shiftedKhinchinLaw g 0 = Measure.dirac (shiftOrder g) := by
  rw [shiftedKhinchinLaw_eq_map_add, khinchinLaw_zero,
    Measure.map_dirac' (measurable_of_countable _), zero_add]

/-- Every `g ∈ K_s` has nonnegative coefficients. -/
theorem InKhinchinShiftedClass.hasNonnegCoeffs {g : ℝ⟦X⟧} (hg : InKhinchinShiftedClass g) :
    HasNonnegCoeffs g := by
  obtain ⟨N, f, _, hf, rfl⟩ := hg
  have hnn := hf.hasNonnegCoeffs
  infer_instance

/-- Inside `[0, R_g)`, the series `∑ coeff n g * t ^ n` is summable for `g ∈ K_s`. -/
theorem InKhinchinShiftedClass.summable_of_lt_radius {g : ℝ⟦X⟧} (hg : InKhinchinShiftedClass g)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < g.radius) :
    Summable fun n : ℕ ↦ coeff n g * t ^ n := by
  obtain ⟨_, hf, _, hrad⟩ := hg.shiftBase_spec
  obtain ⟨R₀, htR₀, _, hdisc⟩ := hf.exists_onOpenDisc_gt (hrad ▸ ht)
  have hnorm : ‖t‖ < R₀ := by rwa [Real.norm_of_nonneg ht0]
  have hf_sum := hdisc.summable_coeff_mul_pow hnorm
  have heq : (fun n : ℕ ↦ coeff n g * t ^ n) = fun n : ℕ ↦
      if n < shiftOrder g then 0
      else coeff (n - shiftOrder g) (shiftBase g) * t ^ (n - shiftOrder g) * t ^ shiftOrder g := by
    ext n
    by_cases hn : n < shiftOrder g
    · have h0 : coeff n g = 0 := by
        rw [hg.shiftBase_spec.2.2.1, coeff_X_pow_mul_apply]
        simp [hn]
      simp [hn, h0]
    · have hle : shiftOrder g ≤ n := Nat.le_of_not_lt hn
      have hcoeff : coeff n g = coeff (n - shiftOrder g) (shiftBase g) := by
        rw [shiftBase_def, coeff_mk, Nat.sub_add_cancel hle]
      rw [ite_eq_right_iff.mpr fun hlt ↦ (hn hlt).elim, hcoeff, mul_assoc, ← pow_add,
        Nat.sub_add_cancel hle]
  rw [heq]
  have hshift : (fun n : ℕ ↦
      if n + shiftOrder g < shiftOrder g then 0
      else coeff (n + shiftOrder g - shiftOrder g) (shiftBase g) *
        t ^ (n + shiftOrder g - shiftOrder g) * t ^ shiftOrder g) =
      fun n : ℕ ↦ coeff n (shiftBase g) * t ^ n * t ^ shiftOrder g := by
    ext n
    rw [ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel]
  exact (summable_nat_add_iff (shiftOrder g)).mp (hshift ▸ hf_sum.mul_right (t ^ shiftOrder g))

private lemma InKhinchinShiftedClass.summable_shiftBase {g : ℝ⟦X⟧} (_hg : InKhinchinShiftedClass g)
    {t : ℝ} (ht0 : 0 < t) (hs : Summable fun n : ℕ ↦ coeff n g * t ^ n) :
    Summable fun k : ℕ ↦ coeff k (shiftBase g) * t ^ k := by
  have hs_shift : Summable fun k : ℕ ↦ coeff (k + shiftOrder g) g * t ^ (k + shiftOrder g) :=
    (summable_nat_add_iff (shiftOrder g)).mpr hs
  have hcongr : (fun k : ℕ ↦ coeff k (shiftBase g) * t ^ k) =
      fun k : ℕ ↦ (coeff (k + shiftOrder g) g * t ^ (k + shiftOrder g)) * (t ^ shiftOrder g)⁻¹ := by
    ext k
    have hcoeff : coeff k (shiftBase g) = coeff (k + shiftOrder g) g := by
      rw [shiftBase_def, coeff_mk]
    rw [hcoeff, pow_add]
    field_simp [pow_ne_zero (shiftOrder g) ht0.ne']
  rw [hcongr]
  exact hs_shift.mul_right _

/-- Boundary evaluation identity $g(t) = t^N f(t)$ for `g ∈ K_s` whenever `0 < t` and
`∑ coeff n g * t ^ n` converges. -/
theorem evalAt_eq_pow_mul_shiftBase_of_summable {g : ℝ⟦X⟧} (hg : InKhinchinShiftedClass g)
    {t : ℝ} (ht0 : 0 < t) (hs : Summable fun n : ℕ ↦ coeff n g * t ^ n) :
    g.evalAt t = t ^ shiftOrder g * (shiftBase g).evalAt t := by
  obtain ⟨_, hf, heq, _⟩ := hg.shiftBase_spec
  have hf_sum := hg.summable_shiftBase ht0 hs
  have hsum_g : g.evalAt t = ∑' n : ℕ, coeff n g * t ^ n := by
    rw [evalAt_def]
    simp only [smul_eq_mul]
  have hsum_f : (shiftBase g).evalAt t = ∑' k : ℕ, coeff k (shiftBase g) * t ^ k := by
    rw [evalAt_def]
    simp only [smul_eq_mul]
  rw [hsum_g, hsum_f, ← hs.sum_add_tsum_nat_add (shiftOrder g)]
  have hzero : ∑ n ∈ Finset.range (shiftOrder g), coeff n g * t ^ n = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    have h0 : coeff n g = 0 := by
      rw [heq, coeff_X_pow_mul_apply]
      simp [hn]
    rw [h0, zero_mul]
  rw [hzero, zero_add, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hcoeff : coeff (k + shiftOrder g) g = coeff k (shiftBase g) := by
    rw [shiftBase_def, coeff_mk]
  rw [hcoeff, pow_add]
  ring

/-- Pointwise mass formula for $Y_t$ on $g \in \mathcal{K}_s$ at any positive summable parameter
`t > 0` (including boundary convergence points $t = R_g$):
$\mathbf{P}(Y_t = n) = b_n t^n / g(t)$ for every $n \ge N$ (and $0$ for $n < N$). -/
theorem shiftedKhinchinLaw_real_singleton_of_summable {g : ℝ⟦X⟧} (hg : InKhinchinShiftedClass g)
    {t : ℝ} (ht0 : 0 < t) (hs : Summable fun n : ℕ ↦ coeff n g * t ^ n) (n : ℕ) :
    (shiftedKhinchinLaw g t).real {n} = coeff n g * t ^ n / g.evalAt t := by
  obtain ⟨_, hf, heq, _⟩ := hg.shiftBase_spec
  set N := shiftOrder g
  set f := shiftBase g
  have hf_sum := hg.summable_shiftBase ht0 hs
  have hgeval : g.evalAt t = t ^ N * f.evalAt t :=
    evalAt_eq_pow_mul_shiftBase_of_summable hg ht0 hs
  have hfpos : 0 < f.evalAt t := hf.evalAt_pos_of_summable ht0.le hf_sum
  rw [shiftedKhinchinLaw_eq_map_add, Measure.real,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton n)]
  by_cases hn : N ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hpre : ((fun m : ℕ ↦ m + N) ⁻¹' {k + N}) = {k} := by
      ext m
      simp
    rw [hpre, ← Measure.real, khinchinLaw_real_singleton_of_summable hf ht0.le hf_sum k]
    have hcoeff : coeff (k + N) g = coeff k f := by
      dsimp only [f]
      rw [shiftBase_def, coeff_mk]
    rw [hcoeff, hgeval, pow_add]
    field_simp [pow_ne_zero N ht0.ne', hfpos.ne']
  · have hlt : n < N := Nat.lt_of_not_le hn
    have hpre : ((fun m : ℕ ↦ m + N) ⁻¹' {n}) = ∅ := by
      ext m
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      omega
    rw [hpre, measure_empty, ENNReal.toReal_zero]
    have hcoeff0 : coeff n g = 0 := by
      rw [heq, coeff_X_pow_mul_apply]
      simp [hlt]
    rw [hcoeff0, zero_mul, zero_div]

/-- Pointwise mass formula for $Y_t$ on $g \in \mathcal{K}_s$ and $t \in (0, R_g)$:
$\mathbf{P}(Y_t = n) = b_n t^n / g(t)$ for every $n \ge N$ (and $0$ for $n < N$). -/
theorem shiftedKhinchinLaw_real_singleton {g : ℝ⟦X⟧} (hg : InKhinchinShiftedClass g) {t : ℝ}
    (ht0 : 0 < t) (ht : ENNReal.ofReal t < g.radius) (n : ℕ) :
    (shiftedKhinchinLaw g t).real {n} = coeff n g * t ^ n / g.evalAt t :=
  shiftedKhinchinLaw_real_singleton_of_summable hg ht0 (hg.summable_of_lt_radius ht0.le ht) n

/-- Probability generating function of `shiftedKhinchinLaw g t` on `[-1, 1]` for any `g ∈ K_s`
and `t > 0` where `∑ coeff n g * t ^ n` converges: $G_{Y_t}(z) = g(t z) / g(t)$. -/
theorem pgf_shiftedKhinchinLaw_of_abs_le_one_of_summable {g : ℝ⟦X⟧}
    (hg : InKhinchinShiftedClass g) {t z : ℝ} (ht0 : 0 < t)
    (hs : Summable fun n : ℕ ↦ coeff n g * t ^ n) (hz : |z| ≤ 1) :
    TauCeti.Probability.pgf id (shiftedKhinchinLaw g t) z = g.evalAt (t * z) / g.evalAt t := by
  have hg_nn := hg.hasNonnegCoeffs
  have hz_sum : Summable fun n : ℕ ↦ coeff n g * (t * z) ^ n := by
    refine Summable.of_norm_bounded (hs.congr fun _ ↦ rfl) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_mul,
      abs_of_nonneg (hg_nn.coeff_nonneg n), abs_of_pos ht0, mul_pow, ← mul_assoc]
    exact mul_le_of_le_one_right
      (mul_nonneg (hg_nn.coeff_nonneg n) (pow_nonneg ht0.le n))
      (pow_le_one₀ (abs_nonneg z) hz)
  have hpgf := TauCeti.Probability.hasSum_pgf_of_integrable (shiftedKhinchinLaw g t)
    (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id hz)
  have hhas : HasSum (fun n : ℕ ↦ coeff n g * (t * z) ^ n / g.evalAt t)
      (g.evalAt (t * z) / g.evalAt t) := by
    have hval : g.evalAt (t * z) = ∑' n : ℕ, coeff n g * (t * z) ^ n := by
      rw [evalAt_def]
      simp only [smul_eq_mul]
    rw [hval]
    exact hz_sum.hasSum.div_const (g.evalAt t)
  refine (hpgf.congr_fun fun n ↦ ?_).unique hhas
  rw [shiftedKhinchinLaw_real_singleton_of_summable hg ht0 hs n, mul_pow]
  ring

end ClassKStar

end Papers.arxiv_2506_18370
