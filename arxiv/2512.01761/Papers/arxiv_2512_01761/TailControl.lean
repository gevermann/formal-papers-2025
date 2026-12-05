module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Solal Martin, Emilie Chouzenoux,
Víctor Elvira, "A novel sequential method for building upper and lower bounds of moments
of distributions", arXiv:2512.01761 (v2), https://arxiv.org/abs/2512.01761. Original paper
copyright (c) 2025-2026 Solal Martin, Emilie Chouzenoux, Víctor Elvira, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_2512_01761.ImportanceSampling
public import Papers.arxiv_2512_01761.PiecewiseEnvelope

import Mathlib.Data.Nat.Pairing
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Sequential Envelope Gaps and Gaussian Outside-Compact Tail Control

Formalization of Section 4.1 (`04_convergence_proofs.tex`, lines 1–321) of Solal Martin,
Emilie Chouzenoux, and Víctor Elvira, *A novel sequential method for building upper and lower
bounds of moments of distributions* (`arXiv:2512.01761v2`), under standard Lean axioms.

We establish:
1. **Sequential envelope-gap monotonicity, continuity, and pointwise convergence**: nonnegativity,
   pointwise antitonicity, and continuity of `n ↦ envelopeGap φ β ν (T n) (hT n)`, nonnegativity
   and antitonicity of the total integral gap `compoundGap f φ β ν (T n) (hT n)`, and pointwise
   convergence to the nonnegative limit `seqEnvelopeGapLimit`.
2. **Gaussian tail majorization on the positive and negative half-lines**: explicit Gaussian
   majorant parameters `posTailSigma`, `posTailMean`, `posTailScale` (`0 < s`) and `negTailSigma`,
   `negTailMean`, `negTailScale` (`s < 0`), half-line majorization for all monomial degrees `k : ℕ`,
   global `funNegPart (monomialFun k)` majorization for all `k : ℕ`, global
   `funPosPart (monomialFun k)` majorization for odd `k`, and global two-Gaussian majorization of
   `|monomialFun k x| * envelopeGap`.
3. **Bienaymé–Chebyshev outside-compact control**: Gaussian tail probability and Lebesgue tail
   integral bounds via `ProbabilityTheory.meas_ge_le_variance_div_sq`, explicit compact truncation
   intervals `posTailCompact` and `negTailCompact`, outside-compact integral bounds `≤ ε / 2` on
   each half-line and `≤ ε` outside their union for all `k : ℕ`, and `funPosPart`/`funNegPart`
   counterparts.
4. **Constructive dense dyadic tangency sequences and even-degree `f⁺` counterexample**: a
   constructive `t₁`-anchored dyadic enumeration `dyadicTangencyPoint` / `dyadicTangencySeq` dense
   in `ℝ`, and a Bayesian logistic counterexample establishing failure of global `funPosPart` tail
   majorization and outside-compact control on `ℝ \ posTailCompact` for even `k ≥ 2` (`f(x) = x^2`
   has positive mass on `(-∞, 0)`).

## Main declarations

- **Sequential gaps & pointwise limit**: `seq_envelopeGap_nonneg_antitone_continuous`,
  `seq_compoundGap_nonneg_and_antitone`, `seqEnvelopeGapLimit`, `seqEnvelopeGapLimit_nonneg`,
  `tendsto_envelopeGap_seqEnvelopeGapLimit`, `exists_nonneg_tendsto_envelopeGap`.
- **Gaussian tail majorants**: `posTailSigma`, `posTailMean`, `posTailScale`, `negTailSigma`,
  `negTailMean`, `negTailScale`, `pow_mul_envelopeGap_le_posTail`,
  `neg_pow_mul_envelopeGap_le_negTail`, `funNegPart_monomialFun_mul_envelopeGap_le`,
  `funPosPart_monomialFun_mul_envelopeGap_le_of_odd`,
  `abs_monomialFun_mul_envelopeGap_le_ite_tails`.
- **Bienaymé–Chebyshev & outside-compact bounds**: `setIntegral_compl_Icc_gaussDensity_le_div_sq`,
  `posTailCompact`, `negTailCompact`, `setIntegral_Ici_diff_posTailCompact_le`,
  `setIntegral_Iic_diff_negTailCompact_le`,
  `setIntegral_compl_posTailCompact_funPosPart_le_of_odd`,
  `setIntegral_compl_negTailCompact_funNegPart_le`,
  `setIntegral_compl_union_tailCompacts_abs_le`.
- **Dense dyadic tangency sequence & counterexample**: `dyadicTangencyPoint`,
  `dyadicTangencySeq`, `dyadicTangencySeq_spec`,
  `not_posTail_pointwise_and_outside_compact_even_monomial`.

## Source correspondence

- Section 4.1 (`04_convergence_proofs.tex`):
  - `\eqref{eq:h_n}`, Lemma 3:
    `seq_envelopeGap_nonneg_antitone_continuous`.
  - `\eqref{eq:G_n}`, Corollary 1:
    `seq_compoundGap_nonneg_and_antitone`, `seqEnvelopeGapLimit`,
    `tendsto_envelopeGap_seqEnvelopeGapLimit`, `exists_nonneg_tendsto_envelopeGap`.
  - Lemma 4(i) (`\label{lemm:compact}`, `\eqref{eq_fplus}`, `\eqref{eq_fmoins}`,
    `\eqref{eq:widetildesigma}`, `\eqref{eq:widehatsigma}`):
    `posTailSigma`, `posTailMean`, `posTailScale`, `negTailSigma`, `negTailMean`, `negTailScale`,
    `pow_mul_envelopeGap_le_posTail`, `neg_pow_mul_envelopeGap_le_negTail`,
    `funNegPart_monomialFun_mul_envelopeGap_le`,
    `funPosPart_monomialFun_mul_envelopeGap_le_of_odd`.
  - Lemma 4(ii) (`\eqref{eq:Bienayme_Chebyshev_basic}`–`\eqref{eq:size_compact_f-}`):
    `setIntegral_compl_Icc_gaussDensity_le_div_sq`, `posTailCompact`, `negTailCompact`,
    `setIntegral_Ici_diff_posTailCompact_le`, `setIntegral_Iic_diff_negTailCompact_le`,
    `setIntegral_compl_posTailCompact_funPosPart_le_of_odd`,
    `setIntegral_compl_negTailCompact_funNegPart_le`,
    `setIntegral_compl_union_tailCompacts_abs_le`.

## Formalization notes

In Lemma 4 and Theorem 1 (`04_convergence_proofs.tex:83, 134, 295, 341`) of `arXiv:2512.01761v2`,
`f^+(x) = \max(x^k, 0)` is treated as vanishing on `(-\infty, 0]` (line 295 writes `f^+(x) = 0` for
`x \in \mathbb{R}^-`). When `k` is even (`k = 2` in Section 6), `f^+(x) = x^k > 0` for `x < 0`,
whereas `\widetilde{K}_\epsilon(s) \subseteq [0, +\infty)`, so both the global pointwise bound on
`x < 0` and the outside-compact bound
`\int_{\mathbb{R} \setminus \widetilde{K}_\epsilon(s)} f^+ h^{(n)} \le \epsilon / 2` can fail
(`not_posTail_pointwise_and_outside_compact_even_monomial`). Splitting `|x^k| = |x|^k` into
`[0, +\infty)` and `(-\infty, 0]` (or restricting the global `f^+` bound to odd `k` and taking
`\widehat{K}_\epsilon(s_1) \cup \widetilde{K}_\epsilon(s_0)` for general `k`) restores all bounds
(`pow_mul_envelopeGap_le_posTail`, `setIntegral_Ici_diff_posTailCompact_le`,
`setIntegral_compl_union_tailCompacts_abs_le`).
-/

public section
noncomputable section

namespace Papers.arxiv_2512_01761

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators NNReal ENNReal

/-! ### 1. Sequential Envelope Gaps and Pointwise Limits -/
section SequentialGaps

/-- Along any monotone-increasing sequence `T : ℕ → Finset ℝ` of nonempty tangency sets, the
piecewise minorants increase pointwise, the piecewise majorants decrease pointwise, and the
envelope gaps `n ↦ envelopeGap φ β ν (T n) (hT n)` are nonnegative, pointwise antitone, and
continuous on `ℝ`. -/
theorem seq_envelopeGap_nonneg_antitone_continuous {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T) :
    (∀ x : ℝ, Monotone (fun n : ℕ ↦ piecewiseMinorant φ β (T n) (hT n) x)) ∧
      (∀ x : ℝ, Antitone (fun n : ℕ ↦ piecewiseMajorant φ ν (T n) (hT n) x)) ∧
      (∀ (n : ℕ) (x : ℝ), 0 ≤ envelopeGap φ β ν (T n) (hT n) x) ∧
      (∀ x : ℝ, Antitone (fun n : ℕ ↦ envelopeGap φ β ν (T n) (hT n) x)) ∧
      ∀ n : ℕ, Continuous (envelopeGap φ β ν (T n) (hT n)) :=
  ⟨fun x _ _ hmn ↦ piecewiseMinorant_mono φ β _ _ (hmono hmn) x,
    fun x _ _ hmn ↦ piecewiseMajorant_anti φ ν _ _ (hmono hmn) x,
    fun n x ↦ envelopeGap_nonneg hβ hν (T n) (hT n) x,
    fun x _ _ hmn ↦ envelopeGap_anti φ β ν _ _ (hmono hmn) x,
    fun n ↦ continuous_envelopeGap φ β ν (T n) (hT n)⟩

/-- Along any monotone-increasing sequence `T : ℕ → Finset ℝ` of nonempty tangency sets and any
polynomially bounded measurable integrand `f`, the integral gap `compoundGap f φ β ν (T n) (hT n)`
equals `∫ x, |f x| * envelopeGap φ β ν (T n) (hT n) x`, is nonnegative and antitone in `n`, while
`compoundLowerBound` is monotone and `compoundUpperBound` is antitone. -/
theorem seq_compoundGap_nonneg_and_antitone {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    (∀ n : ℕ, compoundGap f φ β ν (T n) (hT n) =
        ∫ x : ℝ, |f x| * envelopeGap φ β ν (T n) (hT n) x) ∧
      (∀ n : ℕ, 0 ≤ compoundGap f φ β ν (T n) (hT n)) ∧
      Antitone (fun n : ℕ ↦ compoundGap f φ β ν (T n) (hT n)) ∧
      Monotone (fun n : ℕ ↦ compoundLowerBound f φ β ν (T n) (hT n)) ∧
      Antitone (fun n : ℕ ↦ compoundUpperBound f φ β ν (T n) (hT n)) :=
  ⟨fun n ↦ compoundGap_eq_integral_abs_mul_envelopeGap hβ hν (hT n) hf hbound,
    fun n ↦ compoundGap_nonneg hβ hν (hT n) hf hbound,
    fun _ _ hmn ↦ (compoundBounds_mono_of_subset hβ hν _ _ (hmono hmn) hf hbound).2.2,
    fun _ _ hmn ↦ (compoundBounds_mono_of_subset hβ hν _ _ (hmono hmn) hf hbound).1,
    fun _ _ hmn ↦ (compoundBounds_mono_of_subset hβ hν _ _ (hmono hmn) hf hbound).2.1⟩

/-- Pointwise limit `h(x) = \inf_{n \in \mathbb{N}} h^{(n)}(x)` of the sequential envelope gaps. -/
def seqEnvelopeGapLimit (φ β ν : ℝ → ℝ) (T : ℕ → Finset ℝ)
    (hT : ∀ n : ℕ, (T n).Nonempty) (x : ℝ) : ℝ :=
  ⨅ n : ℕ, envelopeGap φ β ν (T n) (hT n) x

theorem seqEnvelopeGapLimit_apply (φ β ν : ℝ → ℝ) (T : ℕ → Finset ℝ)
    (hT : ∀ n : ℕ, (T n).Nonempty) (x : ℝ) :
    seqEnvelopeGapLimit φ β ν T hT x = ⨅ n : ℕ, envelopeGap φ β ν (T n) (hT n) x := by rfl

/-- Nonnegativity `0 ≤ seqEnvelopeGapLimit φ β ν T hT x` under curvature assumptions. -/
theorem seqEnvelopeGapLimit_nonneg {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    (T : ℕ → Finset ℝ) (hT : ∀ n : ℕ, (T n).Nonempty) (x : ℝ) :
    0 ≤ seqEnvelopeGapLimit φ β ν T hT x :=
  le_ciInf fun n ↦ envelopeGap_nonneg hβ hν (T n) (hT n) x

/-- Pointwise upper bound `seqEnvelopeGapLimit φ β ν T hT x ≤ envelopeGap φ β ν (T n) (hT n) x`. -/
theorem seqEnvelopeGapLimit_le {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    (T : ℕ → Finset ℝ) (hT : ∀ n : ℕ, (T n).Nonempty) (n : ℕ) (x : ℝ) :
    seqEnvelopeGapLimit φ β ν T hT x ≤ envelopeGap φ β ν (T n) (hT n) x :=
  ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact envelopeGap_nonneg hβ hν (T m) (hT m) x⟩ n

/-- Pointwise convergence of `n ↦ envelopeGap φ β ν (T n) (hT n) x` to `seqEnvelopeGapLimit` when
`T` is monotone. -/
theorem tendsto_envelopeGap_seqEnvelopeGapLimit {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ envelopeGap φ β ν (T n) (hT n) x) atTop
      (𝓝 (seqEnvelopeGapLimit φ β ν T hT x)) :=
  tendsto_atTop_ciInf (fun _ _ hmn ↦ envelopeGap_anti φ β ν _ _ (hmono hmn) x)
    ⟨0, by rintro _ ⟨m, rfl⟩; exact envelopeGap_nonneg hβ hν (T m) (hT m) x⟩

/-- Existence of a nonnegative pointwise limit function `h : ℝ → ℝ` for the sequential envelope
gaps `(envelopeGap φ β ν (T n) (hT n))_{n ∈ ℕ}`. -/
theorem exists_nonneg_tendsto_envelopeGap {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T) :
    ∃ h : ℝ → ℝ, (∀ x : ℝ, 0 ≤ h x) ∧
      ∀ x : ℝ, Tendsto (fun n : ℕ ↦ envelopeGap φ β ν (T n) (hT n) x) atTop (𝓝 (h x)) :=
  ⟨seqEnvelopeGapLimit φ β ν T hT, seqEnvelopeGapLimit_nonneg hβ hν T hT,
    tendsto_envelopeGap_seqEnvelopeGapLimit hβ hν hT hmono⟩

end SequentialGaps

/-! ### 2. Gaussian Tail Majorant Parameters and Pointwise Monomial-Gap Bounds -/
section GaussianTailMajorants

/-- Bandwidth `\widetilde{\sigma}(s) = \overline{\sigma}(t_1)` of the positive-axis Gaussian tail
majorant. -/
def posTailSigma (ν : ℝ → ℝ) (t₁ _s : ℝ) : ℝ := majorantSigma ν t₁

theorem posTailSigma_apply (ν : ℝ → ℝ) (t₁ s : ℝ) :
    posTailSigma ν t₁ s = majorantSigma ν t₁ := by rfl

/-- Mean `\widetilde{\mu}(s) = s - \widetilde{\sigma}(s)^2 ((s - \overline{\mu}(t_1)) /
\overline{\sigma}(t_1)^2 - k / s)` of the positive-axis Gaussian tail majorant (`0 < s`). -/
def posTailMean (φ ν : ℝ → ℝ) (t₁ : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  s - posTailSigma ν t₁ s ^ 2 *
    ((s - majorantMean φ ν t₁) / majorantSigma ν t₁ ^ 2 - (k : ℝ) / s)

theorem posTailMean_apply (φ ν : ℝ → ℝ) (t₁ : ℝ) (k : ℕ) (s : ℝ) :
    posTailMean φ ν t₁ k s = s - posTailSigma ν t₁ s ^ 2 *
      ((s - majorantMean φ ν t₁) / majorantSigma ν t₁ ^ 2 - (k : ℝ) / s) := by rfl

/-- Scale `\widetilde{C}(s)` of the positive-axis Gaussian tail majorant (`0 < s`). -/
def posTailScale (φ ν : ℝ → ℝ) (t₁ : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  majorantScale φ ν t₁ * (posTailSigma ν t₁ s / majorantSigma ν t₁) *
    Real.exp (-(s - majorantMean φ ν t₁) ^ 2 / (2 * majorantSigma ν t₁ ^ 2) +
      (k : ℝ) * Real.log s +
      posTailSigma ν t₁ s ^ 2 / 2 *
        ((s - majorantMean φ ν t₁) / majorantSigma ν t₁ ^ 2 - (k : ℝ) / s) ^ 2)

theorem posTailScale_apply (φ ν : ℝ → ℝ) (t₁ : ℝ) (k : ℕ) (s : ℝ) :
    posTailScale φ ν t₁ k s =
      majorantScale φ ν t₁ * (posTailSigma ν t₁ s / majorantSigma ν t₁) *
        Real.exp (-(s - majorantMean φ ν t₁) ^ 2 / (2 * majorantSigma ν t₁ ^ 2) +
          (k : ℝ) * Real.log s +
          posTailSigma ν t₁ s ^ 2 / 2 *
            ((s - majorantMean φ ν t₁) / majorantSigma ν t₁ ^ 2 - (k : ℝ) / s) ^ 2) := by rfl

/-- Bandwidth `\widehat{\sigma}(s) = \overline{\sigma}(t_1)` of the negative-axis Gaussian tail
majorant. -/
def negTailSigma (ν : ℝ → ℝ) (t₁ _s : ℝ) : ℝ := majorantSigma ν t₁

theorem negTailSigma_apply (ν : ℝ → ℝ) (t₁ s : ℝ) :
    negTailSigma ν t₁ s = majorantSigma ν t₁ := by rfl

/-- Mean `\widehat{\mu}(s) = s - \widehat{\sigma}(s)^2 ((s - \overline{\mu}(t_1)) /
\overline{\sigma}(t_1)^2 - k / s)` of the negative-axis Gaussian tail majorant (`s < 0`). -/
def negTailMean (φ ν : ℝ → ℝ) (t₁ : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  s - negTailSigma ν t₁ s ^ 2 *
    ((s - majorantMean φ ν t₁) / majorantSigma ν t₁ ^ 2 - (k : ℝ) / s)

theorem negTailMean_apply (φ ν : ℝ → ℝ) (t₁ : ℝ) (k : ℕ) (s : ℝ) :
    negTailMean φ ν t₁ k s = s - negTailSigma ν t₁ s ^ 2 *
      ((s - majorantMean φ ν t₁) / majorantSigma ν t₁ ^ 2 - (k : ℝ) / s) := by rfl

/-- Scale `\widehat{C}(s)` of the negative-axis Gaussian tail majorant (`s < 0`). -/
def negTailScale (φ ν : ℝ → ℝ) (t₁ : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  majorantScale φ ν t₁ * (negTailSigma ν t₁ s / majorantSigma ν t₁) *
    Real.exp (-(-s + majorantMean φ ν t₁) ^ 2 / (2 * majorantSigma ν t₁ ^ 2) +
      (k : ℝ) * Real.log (-s) +
      negTailSigma ν t₁ s ^ 2 / 2 *
        ((-s + majorantMean φ ν t₁) / majorantSigma ν t₁ ^ 2 + (k : ℝ) / s) ^ 2)

theorem negTailScale_apply (φ ν : ℝ → ℝ) (t₁ : ℝ) (k : ℕ) (s : ℝ) :
    negTailScale φ ν t₁ k s =
      majorantScale φ ν t₁ * (negTailSigma ν t₁ s / majorantSigma ν t₁) *
        Real.exp (-(-s + majorantMean φ ν t₁) ^ 2 / (2 * majorantSigma ν t₁ ^ 2) +
          (k : ℝ) * Real.log (-s) +
          negTailSigma ν t₁ s ^ 2 / 2 *
            ((-s + majorantMean φ ν t₁) / majorantSigma ν t₁ ^ 2 + (k : ℝ) / s) ^ 2) := by rfl

/-- Simplified formula `\widetilde{\mu}(s) = \overline{\mu}(t_1) + \overline{\sigma}(t_1)^2 k / s`
when `0 < ν t₁` and `0 < s`. -/
theorem posTailMean_eq (φ : ℝ → ℝ) {ν : ℝ → ℝ} {t₁ : ℝ} (hν : 0 < ν t₁) (k : ℕ)
    {s : ℝ} (hs : 0 < s) :
    posTailMean φ ν t₁ k s = majorantMean φ ν t₁ + majorantSigma ν t₁ ^ 2 * (k : ℝ) / s := by
  have hσ : majorantSigma ν t₁ ≠ 0 := (majorantSigma_pos hν).ne'
  rw [posTailMean_apply, posTailSigma_apply]
  field_simp [hσ, hs.ne']
  ring

/-- Simplified formula `\widehat{\mu}(s) = \overline{\mu}(t_1) + \overline{\sigma}(t_1)^2 k / s`
when `0 < ν t₁` and `s < 0`. -/
theorem negTailMean_eq (φ : ℝ → ℝ) {ν : ℝ → ℝ} {t₁ : ℝ} (hν : 0 < ν t₁) (k : ℕ)
    {s : ℝ} (hs : s < 0) :
    negTailMean φ ν t₁ k s = majorantMean φ ν t₁ + majorantSigma ν t₁ ^ 2 * (k : ℝ) / s := by
  have hσ : majorantSigma ν t₁ ≠ 0 := (majorantSigma_pos hν).ne'
  rw [negTailMean_apply, negTailSigma_apply]
  field_simp [hσ, hs.ne]
  ring

/-- Strict positivity of `posTailScale φ ν t₁ k s` when `0 < ν t₁` and `0 < s`. -/
theorem posTailScale_pos (φ : ℝ → ℝ) {ν : ℝ → ℝ} {t₁ : ℝ} (hν : 0 < ν t₁) (k : ℕ)
    {s : ℝ} (_hs : 0 < s) :
    0 < posTailScale φ ν t₁ k s := by
  rw [posTailScale_apply, posTailSigma_apply, div_self (majorantSigma_pos hν).ne', mul_one]
  exact mul_pos (majorantScale_pos φ hν) (Real.exp_pos _)

/-- Strict positivity of `negTailScale φ ν t₁ k s` when `0 < ν t₁` and `s < 0`. -/
theorem negTailScale_pos (φ : ℝ → ℝ) {ν : ℝ → ℝ} {t₁ : ℝ} (hν : 0 < ν t₁) (k : ℕ)
    {s : ℝ} (_hs : s < 0) :
    0 < negTailScale φ ν t₁ k s := by
  rw [negTailScale_apply, negTailSigma_apply, div_self (majorantSigma_pos hν).ne', mul_one]
  exact mul_pos (majorantScale_pos φ hν) (Real.exp_pos _)

/-- For `1 ≤ k` and `0 < ν t₁`, there exists `s₀ > 0` with `0 < posTailMean φ ν t₁ k s₀`. -/
theorem exists_pos_posTailMean (φ : ℝ → ℝ) {ν : ℝ → ℝ} {t₁ : ℝ} (hν : 0 < ν t₁)
    {k : ℕ} (hk : 1 ≤ k) : ∃ s₀ > 0, 0 < posTailMean φ ν t₁ k s₀ := by
  have hnum : 0 < majorantSigma ν t₁ ^ 2 * (k : ℝ) :=
    mul_pos (pow_pos (majorantSigma_pos hν) 2) (Nat.cast_pos.mpr hk)
  let M : ℝ := max 1 (1 - majorantMean φ ν t₁)
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  let s₀ : ℝ := majorantSigma ν t₁ ^ 2 * (k : ℝ) / M
  refine ⟨s₀, div_pos hnum hM, ?_⟩
  rw [posTailMean_eq φ hν k (div_pos hnum hM), div_div_cancel₀ hnum.ne']
  linarith [le_max_right 1 (1 - majorantMean φ ν t₁)]

/-- For `1 ≤ k` and `0 < ν t₁`, there exists `s₁ < 0` with `negTailMean φ ν t₁ k s₁ < 0`. -/
theorem exists_neg_negTailMean (φ : ℝ → ℝ) {ν : ℝ → ℝ} {t₁ : ℝ} (hν : 0 < ν t₁)
    {k : ℕ} (hk : 1 ≤ k) : ∃ s₁ < 0, negTailMean φ ν t₁ k s₁ < 0 := by
  have hnum : 0 < majorantSigma ν t₁ ^ 2 * (k : ℝ) :=
    mul_pos (pow_pos (majorantSigma_pos hν) 2) (Nat.cast_pos.mpr hk)
  let M : ℝ := max 1 (1 + majorantMean φ ν t₁)
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  let s₁ : ℝ := -(majorantSigma ν t₁ ^ 2 * (k : ℝ) / M)
  refine ⟨s₁, neg_lt_zero.mpr (div_pos hnum hM), ?_⟩
  rw [negTailMean_eq φ hν k (neg_lt_zero.mpr (div_pos hnum hM)), div_neg, div_div_cancel₀ hnum.ne']
  linarith [le_max_right 1 (1 + majorantMean φ ν t₁)]

private lemma pow_mul_gaussDensity_le_shifted {C μ σ : ℝ} (hC : 0 ≤ C) (hσ : 0 < σ)
    (k : ℕ) {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    x ^ k * (C * gaussDensity μ σ x) ≤
      (C * Real.exp (-(s - μ) ^ 2 / (2 * σ ^ 2) + (k : ℝ) * Real.log s +
        σ ^ 2 / 2 * ((s - μ) / σ ^ 2 - (k : ℝ) / s) ^ 2)) *
        gaussDensity (μ + σ ^ 2 * (k : ℝ) / s) σ x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_mul, zero_div, sub_zero, add_zero]
      have hexp0 : -(s - μ) ^ 2 / (2 * σ ^ 2) + σ ^ 2 / 2 * ((s - μ) / σ ^ 2) ^ 2 = 0 := by
        have hσ2 : σ ^ 2 ≠ 0 := (pow_pos hσ 2).ne'; field_simp [hσ2]; ring
      rw [hexp0, Real.exp_zero, mul_one]
    · rw [zero_pow hk_pos.ne', zero_mul]
      exact mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (gaussDensity_nonneg _ _ _)
  · have hlog : (k : ℝ) * Real.log x ≤ (k : ℝ) * Real.log s + (k : ℝ) / s * (x - s) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hx_pos hs)
      rw [Real.log_div hx_pos.ne' hs.ne'] at h1
      have h2 : Real.log x ≤ Real.log s + (x - s) / s := by
        have : x / s - 1 = (x - s) / s := by field_simp [hs.ne']
        linarith
      have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
      linarith [show (k : ℝ) * (Real.log s + (x - s) / s) =
        (k : ℝ) * Real.log s + (k : ℝ) / s * (x - s) by ring]
    have hxpow : x ^ k = Real.exp ((k : ℝ) * Real.log x) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hx_pos, mul_comm]
    rw [hxpow, gaussDensity_apply, gaussDensity_apply]
    have hinv_pos : 0 < (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := by
      have := Real.pi_pos; positivity
    have hrewrite_l : Real.exp ((k : ℝ) * Real.log x) *
        (C * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)))) =
        C * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
          Real.exp ((k : ℝ) * Real.log x + (-(x - μ) ^ 2 / (2 * σ ^ 2))) := by
      rw [Real.exp_add]; ring
    have hrewrite_r : (C * Real.exp (-(s - μ) ^ 2 / (2 * σ ^ 2) + (k : ℝ) * Real.log s +
        σ ^ 2 / 2 * ((s - μ) / σ ^ 2 - (k : ℝ) / s) ^ 2)) *
        ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
          Real.exp (-(x - (μ + σ ^ 2 * (k : ℝ) / s)) ^ 2 / (2 * σ ^ 2))) =
        C * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
          Real.exp ((-(s - μ) ^ 2 / (2 * σ ^ 2) + (k : ℝ) * Real.log s +
            σ ^ 2 / 2 * ((s - μ) / σ ^ 2 - (k : ℝ) / s) ^ 2) +
            (-(x - (μ + σ ^ 2 * (k : ℝ) / s)) ^ 2 / (2 * σ ^ 2))) := by
      rw [Real.exp_add (_ + _ + _) (-(x - (μ + σ ^ 2 * (k : ℝ) / s)) ^ 2 / (2 * σ ^ 2))]; ring
    rw [hrewrite_l, hrewrite_r]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hC hinv_pos.le)
    have hquad : (-(s - μ) ^ 2 / (2 * σ ^ 2) + (k : ℝ) * Real.log s +
        σ ^ 2 / 2 * ((s - μ) / σ ^ 2 - (k : ℝ) / s) ^ 2) +
        (-(x - (μ + σ ^ 2 * (k : ℝ) / s)) ^ 2 / (2 * σ ^ 2)) =
        (k : ℝ) * Real.log s + (k : ℝ) / s * (x - s) + (-(x - μ) ^ 2 / (2 * σ ^ 2)) := by
      have hσ2 : σ ^ 2 ≠ 0 := (pow_pos hσ 2).ne'
      field_simp [hσ2, hs.ne']; ring
    linarith

/-- Exact factorization of `posTailScale * gaussDensity (posTailMean) (posTailSigma)` when
`0 < ν t₁` and `0 < s`. -/
theorem posTail_gauss_eq (φ : ℝ → ℝ) {ν : ℝ → ℝ} {t₁ : ℝ} (hν : 0 < ν t₁) (k : ℕ)
    {s : ℝ} (hs : 0 < s) (x : ℝ) :
    posTailScale φ ν t₁ k s * gaussDensity (posTailMean φ ν t₁ k s) (posTailSigma ν t₁ s) x =
      (majorantScale φ ν t₁ *
        Real.exp (-(s - majorantMean φ ν t₁) ^ 2 / (2 * majorantSigma ν t₁ ^ 2) +
          (k : ℝ) * Real.log s +
          majorantSigma ν t₁ ^ 2 / 2 *
            ((s - majorantMean φ ν t₁) / majorantSigma ν t₁ ^ 2 - (k : ℝ) / s) ^ 2)) *
        gaussDensity (majorantMean φ ν t₁ + majorantSigma ν t₁ ^ 2 * (k : ℝ) / s)
          (majorantSigma ν t₁) x := by
  rw [posTailScale_apply, posTailMean_eq φ hν k hs, posTailSigma_apply,
    div_self (majorantSigma_pos hν).ne', mul_one]

/-- Positive-half-line Gaussian tail majorization (`0 ≤ x`, `0 < s`, arbitrary `k : ℕ`):
`x ^ k * envelopeGap φ β ν (T n) (hT n) x ≤ posTailScale φ ν t₁ k s *
gaussDensity (posTailMean φ ν t₁ k s) (posTailSigma ν t₁ s) x`. -/
theorem pow_mul_envelopeGap_le_posTail {φ β ν : ℝ → ℝ}
    (hν : HasMinorantCurvature φ ν)
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    {t₁ : ℝ} (ht₁ : t₁ ∈ T 0) (k n : ℕ) {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    x ^ k * envelopeGap φ β ν (T n) (hT n) x ≤
      posTailScale φ ν t₁ k s *
        gaussDensity (posTailMean φ ν t₁ k s) (posTailSigma ν t₁ s) x := by
  have hgap_le : envelopeGap φ β ν (T n) (hT n) x ≤ gaussMajorant φ ν t₁ x := by
    calc envelopeGap φ β ν (T n) (hT n) x
        ≤ envelopeGap φ β ν (T 0) (hT 0) x := envelopeGap_anti φ β ν _ _ (hmono (Nat.zero_le n)) x
      _ ≤ piecewiseMajorant φ ν (T 0) (hT 0) x := by
          rw [envelopeGap_apply]
          exact sub_le_self _ (piecewiseMinorant_nonneg φ β (T 0) (hT 0) x)
      _ ≤ gaussMajorant φ ν t₁ x := piecewiseMajorant_le_gaussMajorant φ ν (hT 0) ht₁ x
  calc x ^ k * envelopeGap φ β ν (T n) (hT n) x
      ≤ x ^ k * gaussMajorant φ ν t₁ x :=
        mul_le_mul_of_nonneg_left hgap_le (pow_nonneg hx k)
    _ = x ^ k * (majorantScale φ ν t₁ *
          gaussDensity (majorantMean φ ν t₁) (majorantSigma ν t₁) x) := by
        rw [gaussMajorant_apply]
    _ ≤ _ := by
        rw [posTail_gauss_eq φ (hν.2.1 t₁) k hs x]
        exact pow_mul_gaussDensity_le_shifted (majorantScale_pos φ (hν.2.1 t₁)).le
          (majorantSigma_pos (hν.2.1 t₁)) k hs hx

/-- Negative-half-line Gaussian tail majorization (`x ≤ 0`, `s < 0`, arbitrary `k : ℕ`):
`(-x) ^ k * envelopeGap φ β ν (T n) (hT n) x ≤ negTailScale φ ν t₁ k s *
gaussDensity (negTailMean φ ν t₁ k s) (negTailSigma ν t₁ s) x`. -/
theorem neg_pow_mul_envelopeGap_le_negTail {φ β ν : ℝ → ℝ}
    (hν : HasMinorantCurvature φ ν)
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    {t₁ : ℝ} (ht₁ : t₁ ∈ T 0) (k n : ℕ) {s x : ℝ} (hs : s < 0) (hx : x ≤ 0) :
    (-x) ^ k * envelopeGap φ β ν (T n) (hT n) x ≤
      negTailScale φ ν t₁ k s *
        gaussDensity (negTailMean φ ν t₁ k s) (negTailSigma ν t₁ s) x := by
  have hgap_le : envelopeGap φ β ν (T n) (hT n) x ≤ gaussMajorant φ ν t₁ x := by
    calc envelopeGap φ β ν (T n) (hT n) x
        ≤ envelopeGap φ β ν (T 0) (hT 0) x := envelopeGap_anti φ β ν _ _ (hmono (Nat.zero_le n)) x
      _ ≤ piecewiseMajorant φ ν (T 0) (hT 0) x := by
          rw [envelopeGap_apply]
          exact sub_le_self _ (piecewiseMinorant_nonneg φ β (T 0) (hT 0) x)
      _ ≤ gaussMajorant φ ν t₁ x := piecewiseMajorant_le_gaussMajorant φ ν (hT 0) ht₁ x
  have hu : 0 < -s := neg_pos.mpr hs
  have hy : 0 ≤ -x := neg_nonneg.mpr hx
  have h1 := pow_mul_gaussDensity_le_shifted (majorantScale_pos φ (hν.2.1 t₁)).le
    (majorantSigma_pos (hν.2.1 t₁)) k hu hy (μ := -majorantMean φ ν t₁)
  have hrefl_in : gaussDensity (-majorantMean φ ν t₁) (majorantSigma ν t₁) (-x) =
      gaussDensity (majorantMean φ ν t₁) (majorantSigma ν t₁) x := by
    rw [gaussDensity_neg, neg_neg]
  have hrefl_out : gaussDensity (-majorantMean φ ν t₁ + majorantSigma ν t₁ ^ 2 * (k : ℝ) / (-s))
      (majorantSigma ν t₁) (-x) =
      gaussDensity (negTailMean φ ν t₁ k s) (negTailSigma ν t₁ s) x := by
    rw [gaussDensity_neg, negTailMean_eq φ (hν.2.1 t₁) k hs, negTailSigma_apply]
    congr 1; rw [div_neg]; ring
  have hscale_eq : majorantScale φ ν t₁ *
      Real.exp (-(-s - -majorantMean φ ν t₁) ^ 2 / (2 * majorantSigma ν t₁ ^ 2) +
        (k : ℝ) * Real.log (-s) +
        majorantSigma ν t₁ ^ 2 / 2 *
          ((-s - -majorantMean φ ν t₁) / majorantSigma ν t₁ ^ 2 - (k : ℝ) / (-s)) ^ 2) =
      negTailScale φ ν t₁ k s := by
    rw [negTailScale_apply, negTailSigma_apply,
      div_self (majorantSigma_pos (hν.2.1 t₁)).ne', mul_one]
    congr 2; rw [div_neg]; ring_nf
  rw [hrefl_in, hrefl_out, hscale_eq] at h1
  exact (mul_le_mul_of_nonneg_left hgap_le (pow_nonneg hy k)).trans
    (by rwa [gaussMajorant_apply])

/-- Global Gaussian tail majorant for `funNegPart (monomialFun k)` (`s < 0`, all `k : ℕ` and
`x : ℝ`). -/
theorem funNegPart_monomialFun_mul_envelopeGap_le {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    {t₁ : ℝ} (ht₁ : t₁ ∈ T 0) (k n : ℕ) {s : ℝ} (hs : s < 0) (x : ℝ) :
    funNegPart (monomialFun k) x * envelopeGap φ β ν (T n) (hT n) x ≤
      negTailScale φ ν t₁ k s *
        gaussDensity (negTailMean φ ν t₁ k s) (negTailSigma ν t₁ s) x := by
  have hgap_nn := envelopeGap_nonneg hβ hν (T n) (hT n) x
  have hrhs_nn : 0 ≤ negTailScale φ ν t₁ k s *
      gaussDensity (negTailMean φ ν t₁ k s) (negTailSigma ν t₁ s) x :=
    mul_nonneg (negTailScale_pos φ (hν.2.1 t₁) k hs).le (gaussDensity_nonneg _ _ _)
  rcases le_or_gt 0 x with hx | hx
  · have hzero : funNegPart (monomialFun k) x = 0 := by
      rw [funNegPart_apply, monomialFun_apply, max_eq_right (neg_nonpos.mpr (pow_nonneg hx k))]
    rw [hzero, zero_mul]; exact hrhs_nn
  · have hle_neg : funNegPart (monomialFun k) x ≤ (-x) ^ k := by
      rw [funNegPart_apply, monomialFun_apply]
      refine max_le ?_ (pow_nonneg (neg_nonneg.mpr hx.le) k)
      calc -(x ^ k) ≤ |-(x ^ k)| := le_abs_self _
        _ = (-x) ^ k := by rw [abs_neg, abs_pow, abs_of_neg hx]
    exact (mul_le_mul_of_nonneg_right hle_neg hgap_nn).trans
      (neg_pow_mul_envelopeGap_le_negTail hν hT hmono ht₁ k n hs hx.le)

/-- Global Gaussian tail majorant for `funPosPart (monomialFun k)` when `Odd k` and `0 < s`. -/
theorem funPosPart_monomialFun_mul_envelopeGap_le_of_odd {φ β ν : ℝ → ℝ}
    (hν : HasMinorantCurvature φ ν)
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    {t₁ : ℝ} (ht₁ : t₁ ∈ T 0) {k : ℕ} (hk : Odd k) (n : ℕ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    funPosPart (monomialFun k) x * envelopeGap φ β ν (T n) (hT n) x ≤
      posTailScale φ ν t₁ k s *
        gaussDensity (posTailMean φ ν t₁ k s) (posTailSigma ν t₁ s) x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [funPosPart_apply, monomialFun_apply, max_eq_left (pow_nonneg hx k)]
    exact pow_mul_envelopeGap_le_posTail hν hT hmono ht₁ k n hs hx
  · have hneg : x ^ k < 0 := hk.pow_neg hx
    rw [funPosPart_apply, monomialFun_apply, max_eq_right hneg.le, zero_mul]
    exact mul_nonneg (posTailScale_pos φ (hν.2.1 t₁) k hs).le (gaussDensity_nonneg _ _ _)

/-- Piecewise two-Gaussian majorization of `|monomialFun k x| * envelopeGap` valid for all `k : ℕ`,
`0 < s₀`, `s₁ < 0`, and `x : ℝ`. -/
theorem abs_monomialFun_mul_envelopeGap_le_ite_tails {φ β ν : ℝ → ℝ}
    (hν : HasMinorantCurvature φ ν)
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    {t₁ : ℝ} (ht₁ : t₁ ∈ T 0) (k n : ℕ) {s₀ s₁ : ℝ} (hs₀ : 0 < s₀) (hs₁ : s₁ < 0) (x : ℝ) :
    |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x ≤
      if 0 ≤ x then
        posTailScale φ ν t₁ k s₀ *
          gaussDensity (posTailMean φ ν t₁ k s₀) (posTailSigma ν t₁ s₀) x
      else
        negTailScale φ ν t₁ k s₁ *
          gaussDensity (negTailMean φ ν t₁ k s₁) (negTailSigma ν t₁ s₁) x := by
  rw [monomialFun_apply, abs_pow]
  split_ifs with hx
  · rw [abs_of_nonneg hx]
    exact pow_mul_envelopeGap_le_posTail hν hT hmono ht₁ k n hs₀ hx
  · rw [abs_of_neg (not_le.mp hx)]
    exact neg_pow_mul_envelopeGap_le_negTail hν hT hmono ht₁ k n hs₁ (not_le.mp hx).le

end GaussianTailMajorants

/-! ### 3. Bienaymé–Chebyshev Gaussian Tail Bound and Outside-Compact Control -/
section OutsideCompactControl

/-- Gaussian Bienaymé–Chebyshev tail integral inequality: for `0 < σ`, `μ : ℝ`, and `0 < b`,
`∫ x in (Set.Icc (μ - b) (μ + b))ᶜ, gaussDensity μ σ x ≤ σ ^ 2 / b ^ 2`. -/
theorem setIntegral_compl_Icc_gaussDensity_le_div_sq {σ : ℝ} (hσ : 0 < σ) (μ : ℝ)
    {b : ℝ} (hb : 0 < b) :
    ∫ x in (Set.Icc (μ - b) (μ + b))ᶜ, gaussDensity μ σ x ≤ σ ^ 2 / b ^ 2 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h0 ↦ (pow_ne_zero 2 hσ.ne') (congrArg NNReal.toReal h0)
  have hLp : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal μ v) :=
    memLp_id_gaussianReal (2 : ℝ≥0) (μ := μ) (v := v)
  have hcheb := meas_ge_le_variance_div_sq hLp hb
  have hm : (gaussianReal μ v)[fun x : ℝ ↦ x] = μ := integral_id_gaussianReal
  have hvar : Var[fun x : ℝ ↦ x; gaussianReal μ v] = σ ^ 2 := variance_fun_id_gaussianReal
  rw [hm, hvar] at hcheb
  have hsub : (Set.Icc (μ - b) (μ + b))ᶜ ⊆ {x : ℝ | b ≤ |x - μ|} := fun x hx ↦ by
    rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
    change b ≤ |x - μ|
    rcases hx with hlt | hgt
    · exact (by linarith : b ≤ -(x - μ)).trans (neg_le_abs _)
    · exact (by linarith : b ≤ x - μ).trans (le_abs_self _)
  have hmeas := (measure_mono hsub).trans hcheb
  rw [gaussianReal_apply_eq_integral μ hv,
    ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ σ ^ 2 / b ^ 2)] at hmeas
  exact hmeas

/-- Right-half-line compact truncation interval
`\widetilde{K}_\varepsilon(s) = [0, \max(0, \widetilde{\mu}(s) + \widetilde{\sigma}(s)
\sqrt{2 \widetilde{C}(s) / \varepsilon})]`. -/
def posTailCompact (φ ν : ℝ → ℝ) (t₁ : ℝ) (k : ℕ) (ε s : ℝ) : Set ℝ :=
  Set.Icc 0 (max 0 (posTailMean φ ν t₁ k s +
    posTailSigma ν t₁ s * Real.sqrt (2 * posTailScale φ ν t₁ k s / ε)))

theorem posTailCompact_def (φ ν : ℝ → ℝ) (t₁ : ℝ) (k : ℕ) (ε s : ℝ) :
    posTailCompact φ ν t₁ k ε s =
      Set.Icc 0 (max 0 (posTailMean φ ν t₁ k s +
        posTailSigma ν t₁ s * Real.sqrt (2 * posTailScale φ ν t₁ k s / ε))) := by rfl

/-- Left-half-line compact truncation interval subtracting the Chebyshev radius
(`04_convergence_proofs.tex:143`):
`\widehat{K}_\varepsilon(s) = [\min(0, \widehat{\mu}(s) - \widehat{\sigma}(s)
\sqrt{2 \widehat{C}(s) / \varepsilon}), 0]`. -/
def negTailCompact (φ ν : ℝ → ℝ) (t₁ : ℝ) (k : ℕ) (ε s : ℝ) : Set ℝ :=
  Set.Icc (min 0 (negTailMean φ ν t₁ k s -
    negTailSigma ν t₁ s * Real.sqrt (2 * negTailScale φ ν t₁ k s / ε))) 0

theorem negTailCompact_def (φ ν : ℝ → ℝ) (t₁ : ℝ) (k : ℕ) (ε s : ℝ) :
    negTailCompact φ ν t₁ k ε s =
      Set.Icc (min 0 (negTailMean φ ν t₁ k s -
        negTailSigma ν t₁ s * Real.sqrt (2 * negTailScale φ ν t₁ k s / ε))) 0 := by rfl

/-- Every `posTailCompact` is compact. -/
theorem isCompact_posTailCompact (φ ν : ℝ → ℝ) (t₁ : ℝ) (k : ℕ) (ε s : ℝ) :
    IsCompact (posTailCompact φ ν t₁ k ε s) := isCompact_Icc

/-- Every `negTailCompact` is compact. -/
theorem isCompact_negTailCompact (φ ν : ℝ → ℝ) (t₁ : ℝ) (k : ℕ) (ε s : ℝ) :
    IsCompact (negTailCompact φ ν t₁ k ε s) := isCompact_Icc

/-- The union `negTailCompact φ ν t₁ k ε s₁ ∪ posTailCompact φ ν t₁ k ε s₀` is a single closed
interval `[min 0 (...), max 0 (...)]`. -/
theorem negTailCompact_union_posTailCompact_eq_Icc (φ ν : ℝ → ℝ) (t₁ : ℝ) (k : ℕ)
    (ε s₀ s₁ : ℝ) :
    negTailCompact φ ν t₁ k ε s₁ ∪ posTailCompact φ ν t₁ k ε s₀ =
      Set.Icc (min 0 (negTailMean φ ν t₁ k s₁ -
        negTailSigma ν t₁ s₁ * Real.sqrt (2 * negTailScale φ ν t₁ k s₁ / ε)))
        (max 0 (posTailMean φ ν t₁ k s₀ +
          posTailSigma ν t₁ s₀ * Real.sqrt (2 * posTailScale φ ν t₁ k s₀ / ε))) :=
  Icc_union_Icc_eq_Icc (min_le_left 0 _) (le_max_left 0 _)

private lemma scaled_gauss_outside_chebyshev_le {C μ σ ε : ℝ} (hC : 0 < C) (hσ : 0 < σ)
    (hε : 0 < ε) {S : Set ℝ}
    (hsub : S ⊆ (Set.Icc (μ - σ * Real.sqrt (2 * C / ε)) (μ + σ * Real.sqrt (2 * C / ε)))ᶜ) :
    ∫ x in S, C * gaussDensity μ σ x ≤ ε / 2 := by
  set b := σ * Real.sqrt (2 * C / ε)
  have h2Cε : 0 < 2 * C / ε := by positivity
  have hb : 0 < b := mul_pos hσ (Real.sqrt_pos.mpr h2Cε)
  have hint : Integrable (fun x ↦ C * gaussDensity μ σ x) :=
    (integrable_gaussDensity hσ μ).const_mul C
  calc ∫ x in S, C * gaussDensity μ σ x
      ≤ ∫ x in (Set.Icc (μ - b) (μ + b))ᶜ, C * gaussDensity μ σ x :=
        setIntegral_mono_set hint.integrableOn
          (ae_of_all _ fun x ↦ mul_nonneg hC.le (gaussDensity_nonneg μ σ x)) hsub.eventuallySubset
    _ = C * ∫ x in (Set.Icc (μ - b) (μ + b))ᶜ, gaussDensity μ σ x := integral_const_mul _ _
    _ ≤ C * (σ ^ 2 / b ^ 2) :=
        mul_le_mul_of_nonneg_left (setIntegral_compl_Icc_gaussDensity_le_div_sq hσ μ hb) hC.le
    _ = ε / 2 := by
        dsimp only [b]; rw [mul_pow, Real.sq_sqrt h2Cε.le]
        have hσ2 : σ ^ 2 ≠ 0 := (pow_pos hσ 2).ne'
        field_simp [hσ2, hC.ne', hε.ne']

/-- Positive-half-line outside-compact bound valid for all `k : ℕ`, `0 < ε`, and `0 < s`:
`∫ x in Set.Ici 0 \ posTailCompact φ ν t₁ k ε s, |monomialFun k x| * envelopeGap ... ≤ ε / 2`. -/
theorem setIntegral_Ici_diff_posTailCompact_le {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    {t₁ : ℝ} (ht₁ : t₁ ∈ T 0) (k n : ℕ) {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    ∫ x in Set.Ici 0 \ posTailCompact φ ν t₁ k ε s,
      |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x ≤ ε / 2 := by
  set C := posTailScale φ ν t₁ k s
  set μ := posTailMean φ ν t₁ k s
  set σ := posTailSigma ν t₁ s
  have hC : 0 < C := posTailScale_pos φ (hν.2.1 t₁) k hs
  have hσ : 0 < σ := by dsimp only [σ]; rw [posTailSigma_apply]; exact majorantSigma_pos (hν.2.1 t₁)
  set S := Set.Ici 0 \ posTailCompact φ ν t₁ k ε s
  have hS : MeasurableSet S := measurableSet_Ici.diff measurableSet_Icc
  have hint_lhs : IntegrableOn
      (fun x ↦ |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x) S :=
    (integrable_abs_mul_envelopeGap hβ hν (hT n)
      (by rw [monomialFun_def]; exact (continuous_pow k).aestronglyMeasurable)
      (abs_monomialFun_le k)).integrableOn
  have hint_rhs : IntegrableOn (fun x ↦ C * gaussDensity μ σ x) S :=
    ((integrable_gaussDensity hσ μ).const_mul C).integrableOn
  have hpt : ∀ x ∈ S, |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x ≤
      C * gaussDensity μ σ x := fun x hx ↦ by
    rw [monomialFun_apply, abs_pow, abs_of_nonneg hx.1]
    exact pow_mul_envelopeGap_le_posTail hν hT hmono ht₁ k n hs hx.1
  have hsub : S ⊆ (Set.Icc (μ - σ * Real.sqrt (2 * C / ε))
      (μ + σ * Real.sqrt (2 * C / ε)))ᶜ := fun x hx hmem ↦ by
    apply hx.2
    rw [posTailCompact_def, mem_Icc]
    exact ⟨hx.1, hmem.2.trans (le_max_right 0 _)⟩
  exact (setIntegral_mono_on hint_lhs hint_rhs hS hpt).trans
    (scaled_gauss_outside_chebyshev_le hC hσ hε hsub)

/-- Negative-half-line outside-compact bound valid for all `k : ℕ`, `0 < ε`, and `s < 0`:
`∫ x in Set.Iic 0 \ negTailCompact φ ν t₁ k ε s, |monomialFun k x| * envelopeGap ... ≤ ε / 2`. -/
theorem setIntegral_Iic_diff_negTailCompact_le {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    {t₁ : ℝ} (ht₁ : t₁ ∈ T 0) (k n : ℕ) {ε s : ℝ} (hε : 0 < ε) (hs : s < 0) :
    ∫ x in Set.Iic 0 \ negTailCompact φ ν t₁ k ε s,
      |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x ≤ ε / 2 := by
  set C := negTailScale φ ν t₁ k s
  set μ := negTailMean φ ν t₁ k s
  set σ := negTailSigma ν t₁ s
  have hC : 0 < C := negTailScale_pos φ (hν.2.1 t₁) k hs
  have hσ : 0 < σ := by dsimp only [σ]; rw [negTailSigma_apply]; exact majorantSigma_pos (hν.2.1 t₁)
  set S := Set.Iic 0 \ negTailCompact φ ν t₁ k ε s
  have hS : MeasurableSet S := measurableSet_Iic.diff measurableSet_Icc
  have hint_lhs : IntegrableOn
      (fun x ↦ |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x) S :=
    (integrable_abs_mul_envelopeGap hβ hν (hT n)
      (by rw [monomialFun_def]; exact (continuous_pow k).aestronglyMeasurable)
      (abs_monomialFun_le k)).integrableOn
  have hint_rhs : IntegrableOn (fun x ↦ C * gaussDensity μ σ x) S :=
    ((integrable_gaussDensity hσ μ).const_mul C).integrableOn
  have hpt : ∀ x ∈ S, |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x ≤
      C * gaussDensity μ σ x := fun x hx ↦ by
    rw [monomialFun_apply, abs_pow, abs_of_nonpos hx.1]
    exact neg_pow_mul_envelopeGap_le_negTail hν hT hmono ht₁ k n hs hx.1
  have hsub : S ⊆ (Set.Icc (μ - σ * Real.sqrt (2 * C / ε))
      (μ + σ * Real.sqrt (2 * C / ε)))ᶜ := fun x hx hmem ↦ by
    apply hx.2
    rw [negTailCompact_def, mem_Icc]
    exact ⟨(min_le_right 0 _).trans hmem.1, hx.1⟩
  exact (setIntegral_mono_on hint_lhs hint_rhs hS hpt).trans
    (scaled_gauss_outside_chebyshev_le hC hσ hε hsub)

/-- Global outside-compact bound for `funPosPart (monomialFun k)` when `Odd k`, `0 < ε`, and
`0 < s`:
`∫ x in (posTailCompact φ ν t₁ k ε s)ᶜ, funPosPart (monomialFun k) x * envelopeGap ... ≤ ε / 2`. -/
theorem setIntegral_compl_posTailCompact_funPosPart_le_of_odd {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    {t₁ : ℝ} (ht₁ : t₁ ∈ T 0) {k : ℕ} (hk : Odd k) (n : ℕ)
    {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    ∫ x in (posTailCompact φ ν t₁ k ε s)ᶜ,
      funPosPart (monomialFun k) x * envelopeGap φ β ν (T n) (hT n) x ≤ ε / 2 := by
  have hmeas_pos : MeasurableSet (posTailCompact φ ν t₁ k ε s) := measurableSet_Icc
  have hmeas_ray : MeasurableSet (Set.Ici (0 : ℝ) \ posTailCompact φ ν t₁ k ε s) :=
    measurableSet_Ici.diff hmeas_pos
  have hind : ∫ x in (posTailCompact φ ν t₁ k ε s)ᶜ,
      funPosPart (monomialFun k) x * envelopeGap φ β ν (T n) (hT n) x =
      ∫ x in Set.Ici 0 \ posTailCompact φ ν t₁ k ε s,
        |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x := by
    rw [← integral_indicator hmeas_pos.compl, ← integral_indicator hmeas_ray]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hxK : x ∈ posTailCompact φ ν t₁ k ε s
    · rw [Set.indicator_of_notMem (show x ∉ (posTailCompact φ ν t₁ k ε s)ᶜ from not_not.mpr hxK),
        Set.indicator_of_notMem (show x ∉ Set.Ici (0 : ℝ) \ posTailCompact φ ν t₁ k ε s from
          fun h ↦ h.2 hxK)]
    · by_cases hx0 : 0 ≤ x
      · rw [Set.indicator_of_mem (show x ∈ (posTailCompact φ ν t₁ k ε s)ᶜ from hxK),
          Set.indicator_of_mem (show x ∈ Set.Ici (0 : ℝ) \ posTailCompact φ ν t₁ k ε s from
            ⟨hx0, hxK⟩)]
        rw [funPosPart_apply, monomialFun_apply, abs_of_nonneg (pow_nonneg hx0 k),
          max_eq_left (pow_nonneg hx0 k)]
      · rw [Set.indicator_of_mem (show x ∈ (posTailCompact φ ν t₁ k ε s)ᶜ from hxK),
          Set.indicator_of_notMem (show x ∉ Set.Ici (0 : ℝ) \ posTailCompact φ ν t₁ k ε s from
            fun h ↦ hx0 h.1)]
        rw [funPosPart_apply, monomialFun_apply,
          max_eq_right (hk.pow_neg (not_le.mp hx0)).le, zero_mul]
  rw [hind]
  exact setIntegral_Ici_diff_posTailCompact_le hβ hν hT hmono ht₁ k n hε hs

/-- Global outside-compact bound for `funNegPart (monomialFun k)` over `negTailCompact`
(`04_convergence_proofs.tex:143, 147`; valid for all `k : ℕ`, `0 < ε`, and `s < 0`). -/
theorem setIntegral_compl_negTailCompact_funNegPart_le {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    {t₁ : ℝ} (ht₁ : t₁ ∈ T 0) (k n : ℕ) {ε s : ℝ} (hε : 0 < ε) (hs : s < 0) :
    ∫ x in (negTailCompact φ ν t₁ k ε s)ᶜ,
      funNegPart (monomialFun k) x * envelopeGap φ β ν (T n) (hT n) x ≤ ε / 2 := by
  have hmeas_neg : MeasurableSet (negTailCompact φ ν t₁ k ε s) := measurableSet_Icc
  have hmeas_ray : MeasurableSet (Set.Iic (0 : ℝ) \ negTailCompact φ ν t₁ k ε s) :=
    measurableSet_Iic.diff hmeas_neg
  have hmk : AEStronglyMeasurable (monomialFun k) volume := by
    rw [monomialFun_def]; exact (continuous_pow k).aestronglyMeasurable
  have hint_lhs : IntegrableOn
      (fun x ↦ funNegPart (monomialFun k) x * envelopeGap φ β ν (T n) (hT n) x)
      (negTailCompact φ ν t₁ k ε s)ᶜ := by
    refine ((integrable_funNegPart_mul_piecewiseMajorant φ (hT n)
      (fun r _ ↦ hν.2.1 r) hmk (abs_monomialFun_le k)).sub
      (integrable_funNegPart_mul_piecewiseMinorant hβ hν (hT n)
        hmk (abs_monomialFun_le k))).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply, envelopeGap_apply, mul_sub]) |>.integrableOn
  have hint_rhs : Integrable (fun x ↦ Set.indicator (Set.Iic 0 \ negTailCompact φ ν t₁ k ε s)
      (fun y ↦ |monomialFun k y| * envelopeGap φ β ν (T n) (hT n) y) x) :=
    (integrable_abs_mul_envelopeGap hβ hν (hT n) hmk (abs_monomialFun_le k)).indicator hmeas_ray
  have hle : ∫ x in (negTailCompact φ ν t₁ k ε s)ᶜ,
      funNegPart (monomialFun k) x * envelopeGap φ β ν (T n) (hT n) x ≤
      ∫ x in Set.Iic 0 \ negTailCompact φ ν t₁ k ε s,
        |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x := by
    rw [← integral_indicator hmeas_neg.compl, ← integral_indicator hmeas_ray]
    refine integral_mono (hint_lhs.integrable_indicator hmeas_neg.compl) hint_rhs fun x ↦ ?_
    have hgap_nn := envelopeGap_nonneg hβ hν (T n) (hT n) x
    by_cases hxK : x ∈ negTailCompact φ ν t₁ k ε s
    · rw [Set.indicator_of_notMem (show x ∉ (negTailCompact φ ν t₁ k ε s)ᶜ from not_not.mpr hxK),
        Set.indicator_of_notMem (show x ∉ Set.Iic (0 : ℝ) \ negTailCompact φ ν t₁ k ε s from
          fun h ↦ h.2 hxK)]
    · by_cases hx0 : x ≤ 0
      · rw [Set.indicator_of_mem (show x ∈ (negTailCompact φ ν t₁ k ε s)ᶜ from hxK),
          Set.indicator_of_mem (show x ∈ Set.Iic (0 : ℝ) \ negTailCompact φ ν t₁ k ε s from
            ⟨hx0, hxK⟩)]
        dsimp only
        refine mul_le_mul_of_nonneg_right ?_ hgap_nn
        rw [funNegPart_apply]
        exact max_le (neg_le_abs _) (abs_nonneg _)
      · rw [Set.indicator_of_mem (show x ∈ (negTailCompact φ ν t₁ k ε s)ᶜ from hxK),
          Set.indicator_of_notMem (show x ∉ Set.Iic (0 : ℝ) \ negTailCompact φ ν t₁ k ε s from
            fun h ↦ hx0 h.1)]
        dsimp only
        rw [funNegPart_apply, monomialFun_apply,
          max_eq_right (neg_nonpos.mpr (pow_nonneg (not_le.mp hx0).le k)), zero_mul]
  exact hle.trans (setIntegral_Iic_diff_negTailCompact_le hβ hν hT hmono ht₁ k n hε hs)

/-- Combined two-sided outside-compact bound valid for all monomial degrees `k : ℕ` (even and odd,
including `k = 0`), `0 < ε`, `0 < s₀`, and `s₁ < 0`:
`∫ x in (negTailCompact φ ν t₁ k ε s₁ ∪ posTailCompact φ ν t₁ k ε s₀)ᶜ,
|monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x ≤ ε`. -/
theorem setIntegral_compl_union_tailCompacts_abs_le {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    {t₁ : ℝ} (ht₁ : t₁ ∈ T 0) (k n : ℕ) {ε s₀ s₁ : ℝ}
    (hε : 0 < ε) (hs₀ : 0 < s₀) (hs₁ : s₁ < 0) :
    ∫ x in (negTailCompact φ ν t₁ k ε s₁ ∪ posTailCompact φ ν t₁ k ε s₀)ᶜ,
      |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x ≤ ε := by
  set K := negTailCompact φ ν t₁ k ε s₁ ∪ posTailCompact φ ν t₁ k ε s₀
  set g := fun x : ℝ ↦ |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x
  have hmeas_neg : MeasurableSet (negTailCompact φ ν t₁ k ε s₁) := measurableSet_Icc
  have hmeas_pos : MeasurableSet (posTailCompact φ ν t₁ k ε s₀) := measurableSet_Icc
  have hmeas_l : MeasurableSet (Set.Iic (0 : ℝ) \ negTailCompact φ ν t₁ k ε s₁) :=
    measurableSet_Iic.diff hmeas_neg
  have hmeas_r : MeasurableSet (Set.Ici (0 : ℝ) \ posTailCompact φ ν t₁ k ε s₀) :=
    measurableSet_Ici.diff hmeas_pos
  have hg : Integrable g := integrable_abs_mul_envelopeGap hβ hν (hT n)
    (by rw [monomialFun_def]; exact (continuous_pow k).aestronglyMeasurable) (abs_monomialFun_le k)
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦
    mul_nonneg (abs_nonneg _) (envelopeGap_nonneg hβ hν (T n) (hT n) x)
  have hK : MeasurableSet K := hmeas_neg.union hmeas_pos
  have hpoint : ∀ x : ℝ, Set.indicator Kᶜ g x ≤
      Set.indicator (Set.Iic 0 \ negTailCompact φ ν t₁ k ε s₁) g x +
        Set.indicator (Set.Ici 0 \ posTailCompact φ ν t₁ k ε s₀) g x := fun x ↦ by
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_notMem (show x ∉ Kᶜ from not_not.mpr hxK) g]
      exact add_nonneg (Set.indicator_nonneg (fun y _ ↦ hg_nn y) x)
        (Set.indicator_nonneg (fun y _ ↦ hg_nn y) x)
    · have hx_neg : x ∉ negTailCompact φ ν t₁ k ε s₁ := fun h ↦ hxK (Or.inl h)
      have hx_pos : x ∉ posTailCompact φ ν t₁ k ε s₀ := fun h ↦ hxK (Or.inr h)
      rcases le_or_gt x 0 with hx0 | hx0
      · have hL : Set.indicator (Set.Iic 0 \ negTailCompact φ ν t₁ k ε s₁) g x = g x :=
          Set.indicator_of_mem (show x ∈ Set.Iic 0 \ negTailCompact φ ν t₁ k ε s₁ from
            ⟨hx0, hx_neg⟩) g
        rw [Set.indicator_of_mem (show x ∈ Kᶜ from hxK) g, hL]
        exact le_add_of_nonneg_right (Set.indicator_nonneg (fun y _ ↦ hg_nn y) x)
      · have hR : Set.indicator (Set.Ici 0 \ posTailCompact φ ν t₁ k ε s₀) g x = g x :=
          Set.indicator_of_mem (show x ∈ Set.Ici 0 \ posTailCompact φ ν t₁ k ε s₀ from
            ⟨hx0.le, hx_pos⟩) g
        rw [Set.indicator_of_mem (show x ∈ Kᶜ from hxK) g, hR]
        exact le_add_of_nonneg_left (Set.indicator_nonneg (fun y _ ↦ hg_nn y) x)
  have hi_neg := hg.indicator hmeas_l
  have hi_pos := hg.indicator hmeas_r
  calc ∫ x in Kᶜ, g x
      = ∫ x, Set.indicator Kᶜ g x := (integral_indicator hK.compl).symm
    _ ≤ ∫ x, (Set.indicator (Set.Iic 0 \ negTailCompact φ ν t₁ k ε s₁) g x +
          Set.indicator (Set.Ici 0 \ posTailCompact φ ν t₁ k ε s₀) g x) :=
        integral_mono (hg.indicator hK.compl) (hi_neg.add hi_pos) hpoint
    _ = (∫ x in Set.Iic 0 \ negTailCompact φ ν t₁ k ε s₁, g x) +
          ∫ x in Set.Ici 0 \ posTailCompact φ ν t₁ k ε s₀, g x := by
        rw [integral_add hi_neg hi_pos, integral_indicator hmeas_l, integral_indicator hmeas_r]
    _ ≤ ε / 2 + ε / 2 := add_le_add
        (setIntegral_Iic_diff_negTailCompact_le hβ hν hT hmono ht₁ k n hε hs₁)
        (setIntegral_Ici_diff_posTailCompact_le hβ hν hT hmono ht₁ k n hε hs₀)
    _ = ε := add_halves ε

end OutsideCompactControl

/-! ### 4. Dense Dyadic Tangency Enumeration and Bayesian Logistic Counterexample -/
section DiscrepancyCounterexamples

/-- Surjective integer decoding of natural numbers (`2m ↦ m`, `2m + 1 ↦ -(m + 1)`). -/
def decodeIntNat (m : ℕ) : ℤ :=
  if m % 2 = 0 then ((m / 2 : ℕ) : ℤ) else -((m / 2 + 1 : ℕ) : ℤ)

theorem decodeIntNat_def (m : ℕ) :
    decodeIntNat m = if m % 2 = 0 then ((m / 2 : ℕ) : ℤ) else -((m / 2 + 1 : ℕ) : ℤ) := by
  rfl

private lemma surjective_decodeIntNat : Function.Surjective decodeIntNat := fun z ↦ by
  rcases le_or_gt 0 z with hz | hz
  · refine ⟨2 * z.toNat, ?_⟩
    have hmod : (2 * z.toNat) % 2 = 0 := by omega
    have hdiv : (2 * z.toNat) / 2 = z.toNat := by omega
    simp only [decodeIntNat_def, hmod, ↓reduceIte, hdiv, Int.toNat_of_nonneg hz]
  · set a : ℕ := (-z - 1).toNat
    refine ⟨2 * a + 1, ?_⟩
    have hmod : (2 * a + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * a + 1) / 2 = a := by omega
    simp only [decodeIntNat_def, hmod, ↓reduceIte, hdiv]
    have ha : (a : ℤ) = -z - 1 := Int.toNat_of_nonneg (by omega)
    push_cast; omega

/-- Constructive `t₁`-anchored enumeration of dyadic rationals on `ℝ`: `0 ↦ t₁` and `m + 1` maps to
`z / 2 ^ d` decoded via `Nat.unpair m`. -/
def dyadicTangencyPoint (t₁ : ℝ) : ℕ → ℝ
  | 0 => t₁
  | m + 1 =>
    let p := Nat.unpair m
    (decodeIntNat p.2 : ℝ) / (2 : ℝ) ^ p.1

theorem dyadicTangencyPoint_def (t₁ : ℝ) (n : ℕ) :
    dyadicTangencyPoint t₁ n =
      match n with
      | 0 => t₁
      | m + 1 => (decodeIntNat (Nat.unpair m).2 : ℝ) / (2 : ℝ) ^ (Nat.unpair m).1 := by
  rfl

@[simp, grind =] theorem dyadicTangencyPoint_zero (t₁ : ℝ) :
    dyadicTangencyPoint t₁ 0 = t₁ := by rfl

/-- Constructive monotone sequence of nonempty finite dyadic tangency sets anchored at `T 0 = {t₁}`,
adding at most one point per iteration. -/
def dyadicTangencySeq (t₁ : ℝ) (n : ℕ) : Finset ℝ :=
  (Finset.range (n + 1)).image (dyadicTangencyPoint t₁)

theorem dyadicTangencySeq_def (t₁ : ℝ) (n : ℕ) :
    dyadicTangencySeq t₁ n = (Finset.range (n + 1)).image (dyadicTangencyPoint t₁) := by rfl

/-- `dyadicTangencySeq t₁` starts at `{t₁}`, is nonempty and monotone, and its union is dense in
`ℝ`. -/
theorem dyadicTangencySeq_spec (t₁ : ℝ) :
    dyadicTangencySeq t₁ 0 = {t₁} ∧
      (∀ n : ℕ, (dyadicTangencySeq t₁ n).Nonempty) ∧
      Monotone (dyadicTangencySeq t₁) ∧
      Dense (⋃ n : ℕ, (dyadicTangencySeq t₁ n : Set ℝ)) := by
  refine ⟨by simp [dyadicTangencySeq_def],
    fun n ↦ ⟨t₁, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), rfl⟩⟩,
    fun m n hmn ↦ Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1)), ?_⟩
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  let z : ℤ := ⌊x * (2 : ℝ) ^ d⌋
  obtain ⟨code, hcode⟩ := surjective_decodeIntNat z
  let idx := Nat.pair d code
  refine ⟨(z : ℝ) / (2 : ℝ) ^ d, ⟨?_, ?_⟩⟩
  · rw [Metric.mem_ball, Real.dist_eq]
    have hfl1 : (z : ℝ) ≤ x * (2 : ℝ) ^ d := Int.floor_le _
    have hfl2 : x * (2 : ℝ) ^ d < (z : ℝ) + 1 := Int.lt_floor_add_one _
    have hdiv1 : (z : ℝ) / (2 : ℝ) ^ d ≤ x := (div_le_iff₀ h2d_pos).mpr hfl1
    have hdiv2 : x - (z : ℝ) / (2 : ℝ) ^ d < (1 / 2 : ℝ) ^ d := by
      have h12 : (1 / 2 : ℝ) ^ d = 1 / (2 : ℝ) ^ d := one_div_pow 2 d
      rw [h12, lt_div_iff₀ h2d_pos, sub_mul, div_mul_cancel₀ _ h2d_pos.ne']
      linarith
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  · refine Set.mem_iUnion.mpr ⟨idx + 1, Finset.mem_coe.mpr (Finset.mem_image.mpr ?_)⟩
    refine ⟨idx + 1, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
    rw [dyadicTangencyPoint_def]
    dsimp only [idx]
    rw [Nat.unpair_pair, hcode]

private lemma bayesianLogistic_unit_gap_lower_on_neg_interval :
    let y : Fin 1 → ℝ := fun _ ↦ 1
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let φ := bayesianLogisticPotential 1 1 y w
    let β := bayesianLogisticBeta 1 y w
    let ν := bayesianLogisticNu 1
    let c : ℝ := 1 / 2 * Real.exp (-3 / 2) * (1 - Real.exp (-1 / 8))
    0 < c ∧
      (∀ x ∈ Set.Icc (-2 : ℝ) (-1), c ≤ envelopeGap φ β ν {0} (Finset.singleton_nonempty 0) x) ∧
      envelopeGap φ β ν {0} (Finset.singleton_nonempty 0) (-1) =
        1 / 2 * (1 - Real.exp (-1 / 8)) := by
  intro y w φ β ν c
  have h1m : 0 < 1 - Real.exp (-1 / 8 : ℝ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hφ0 : φ 0 = Real.log 2 := by
    dsimp only [φ, y, w]; rw [bayesianLogisticPotential_apply]; simp; norm_num
  have hdφ0 : deriv φ 0 = 1 / 2 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * 1 ^ 2)) 0 0 :=
      (((hasDerivAt_id (0 : ℝ)).pow 2).div_const (2 * 1 ^ 2)).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + Real.exp (1 * 1 * x))) (1 / 2) 0 := by
      have hfn : (fun x : ℝ ↦ Real.log (1 + Real.exp (1 * 1 * x))) = logisticPotential := by
        ext x; simp [logisticPotential_apply]
      rw [hfn]
      have hd := (differentiable_logisticPotential 0).hasDerivAt
      rw [deriv_logisticPotential] at hd
      exact hd.congr_deriv (by norm_num)
    have hfn : φ = fun x : ℝ ↦ x ^ 2 / (2 * 1 ^ 2) +
        Real.log (1 + Real.exp (1 * 1 * x)) - Real.log 1 := by
      ext x; dsimp only [φ, y, w]; rw [bayesianLogisticPotential_apply]; simp
    rw [hfn]; exact (((h1.add h2).sub_const (Real.log 1)).congr_deriv (by ring)).deriv
  have hβ0 : β 0 = 5 / 4 := by
    dsimp only [β, y, w]
    rw [bayesianLogisticBeta_apply, Fin.sum_univ_one, mul_zero, logisticPsi_zero]
    norm_num
  have hν0 : ν 0 = 1 := by dsimp only [ν]; rw [bayesianLogisticNu_apply]; norm_num
  have hgap_eq : ∀ x : ℝ, envelopeGap φ β ν {0} (Finset.singleton_nonempty 0) x =
      1 / 2 * Real.exp (-(1 / 2 * x + 1 / 2 * x ^ 2)) * (1 - Real.exp (-(x ^ 2 / 8))) := fun x ↦ by
    rw [envelopeGap_singleton, gaussMajorant_eq_exp φ (by rw [hν0]; norm_num),
      gaussMinorant_eq_exp φ (by rw [hβ0]; norm_num), hφ0, hdφ0, hν0, hβ0]
    have hmaj : Real.exp (-(Real.log 2 + 1 / 2 * (x - 0) + 1 / 2 * (x - 0) ^ 2)) =
        1 / 2 * Real.exp (-(1 / 2 * x + 1 / 2 * x ^ 2)) := by
      rw [show -(Real.log 2 + 1 / 2 * (x - 0) + 1 / 2 * (x - 0) ^ 2) =
          -Real.log 2 + -(1 / 2 * x + 1 / 2 * x ^ 2) by ring,
        Real.exp_add, Real.exp_neg, Real.exp_log two_pos]
      ring
    have hmin : Real.exp (-(Real.log 2 + 1 / 2 * (x - 0) + 5 / 4 / 2 * (x - 0) ^ 2)) =
        1 / 2 * Real.exp (-(1 / 2 * x + 1 / 2 * x ^ 2)) * Real.exp (-(x ^ 2 / 8)) := by
      rw [show -(Real.log 2 + 1 / 2 * (x - 0) + 5 / 4 / 2 * (x - 0) ^ 2) =
          -Real.log 2 + -(1 / 2 * x + 1 / 2 * x ^ 2) + -(x ^ 2 / 8) by ring,
        Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log two_pos]
      ring
    rw [hmaj, hmin]; ring
  refine ⟨hc_pos, fun x hx ↦ ?_, ?_⟩
  · rw [hgap_eq x]
    have hx2_ge : 1 ≤ x ^ 2 := by nlinarith [hx.1, hx.2]
    have hquad_le : (-3 / 2 : ℝ) ≤ -(1 / 2 * x + 1 / 2 * x ^ 2) := by nlinarith [hx.1, hx.2]
    have hexp1 : Real.exp (-3 / 2 : ℝ) ≤ Real.exp (-(1 / 2 * x + 1 / 2 * x ^ 2)) :=
      Real.exp_le_exp.mpr hquad_le
    have hexp2 : 1 - Real.exp (-1 / 8 : ℝ) ≤ 1 - Real.exp (-(x ^ 2 / 8)) :=
      sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1
    dsimp only [c]
    calc 1 / 2 * Real.exp (-3 / 2) * (1 - Real.exp (-1 / 8))
        ≤ 1 / 2 * Real.exp (-(1 / 2 * x + 1 / 2 * x ^ 2)) * (1 - Real.exp (-1 / 8)) := by
          gcongr
      _ ≤ 1 / 2 * Real.exp (-(1 / 2 * x + 1 / 2 * x ^ 2)) * (1 - Real.exp (-(x ^ 2 / 8))) := by
          gcongr
  · rw [hgap_eq (-1)]; norm_num

/-- On the Bayesian logistic posterior (`A = 1`, `s = 1`, `J = 1`, `y = 1`, `w = 1`) with dense
monotone tangency sets starting at `T 0 = {0}` and even monomial degree `k = 2` (`f(x) = x^2`), all
standing curvature and density assumptions hold, yet:
1. at `s = 1 > 0` and `x = -1`, `funPosPart (monomialFun 2) (-1) * envelopeGap ... (-1)` strictly
   exceeds `posTailScale * gaussDensity`;
2. there exists `ε > 0` such that for **every** `s > 0`, the outside-compact integral over
   `(posTailCompact φ ν 0 2 ε s)ᶜ` strictly exceeds `ε / 2`. -/
theorem not_posTail_pointwise_and_outside_compact_even_monomial :
    let y : Fin 1 → ℝ := fun _ ↦ 1
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let φ := bayesianLogisticPotential 1 1 y w
    let β := bayesianLogisticBeta 1 y w
    let ν := bayesianLogisticNu 1
    ∃ (T : ℕ → Finset ℝ) (hT : ∀ n : ℕ, (T n).Nonempty),
      HasMajorantCurvature φ β ∧ HasMinorantCurvature φ ν ∧ Continuous β ∧
      T 0 = {0} ∧ Monotone T ∧ Dense (⋃ n : ℕ, (T n : Set ℝ)) ∧
      ¬ (funPosPart (monomialFun 2) (-1) * envelopeGap φ β ν (T 0) (hT 0) (-1) ≤
          posTailScale φ ν 0 2 1 *
            gaussDensity (posTailMean φ ν 0 2 1) (posTailSigma ν 0 1) (-1)) ∧
      ∃ ε > 0, ∀ s > 0,
        ¬ (∫ x in (posTailCompact φ ν 0 2 ε s)ᶜ,
            funPosPart (monomialFun 2) x * envelopeGap φ β ν (T 0) (hT 0) x ≤ ε / 2) := by
  intro y w φ β ν
  obtain ⟨hT0, hT, hmono, hdense⟩ := dyadicTangencySeq_spec 0
  obtain ⟨hc_pos, hc_bd, hgap_m1⟩ := bayesianLogistic_unit_gap_lower_on_neg_interval
  have hβ : HasMajorantCurvature φ β := hasMajorantCurvature_bayesianLogisticPotential 1 one_pos y w
  have hν : HasMinorantCurvature φ ν := hasMinorantCurvature_bayesianLogisticPotential 1 one_pos y w
  refine ⟨dyadicTangencySeq 0, hT, hβ, hν, continuous_bayesianLogisticBeta 1 y w, hT0, hmono,
    hdense, not_le.mpr ?_, ?_⟩
  · have hlhs : funPosPart (monomialFun 2) (-1) *
        envelopeGap φ β ν (dyadicTangencySeq 0 0) (hT 0) (-1) =
        1 / 2 * (1 - Real.exp (-1 / 8)) := by
      have heq0 : envelopeGap φ β ν (dyadicTangencySeq 0 0) (hT 0) (-1) =
          envelopeGap φ β ν {0} (Finset.singleton_nonempty 0) (-1) := by congr 1
      rw [heq0]
      change funPosPart (monomialFun 2) (-1) *
        envelopeGap (bayesianLogisticPotential 1 1 y w) (bayesianLogisticBeta 1 y w)
          (bayesianLogisticNu 1) {0} (Finset.singleton_nonempty 0) (-1) = _
      rw [hgap_m1, funPosPart_apply, monomialFun_apply]; norm_num
    have hν0 : ν 0 = 1 := by dsimp only [ν]; rw [bayesianLogisticNu_apply]; norm_num
    have hσ0 : majorantSigma ν 0 = 1 := by rw [majorantSigma_apply, hν0]; simp
    have hφ0 : φ 0 = Real.log 2 := by
      dsimp only [φ, y, w]; rw [bayesianLogisticPotential_apply]; simp; norm_num
    have hdφ0 : deriv φ 0 = 1 / 2 := by
      have hfn : φ = fun x : ℝ ↦ x ^ 2 / (2 * 1 ^ 2) + logisticPotential x - 0 := by
        ext x; dsimp only [φ, y, w]
        rw [bayesianLogisticPotential_apply, logisticPotential_apply]; simp
      rw [hfn]
      have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * 1 ^ 2)) 0 0 :=
        (((hasDerivAt_id (0 : ℝ)).pow 2).div_const (2 * 1 ^ 2)).congr_deriv (by norm_num)
      have hd2 := (differentiable_logisticPotential 0).hasDerivAt
      rw [deriv_logisticPotential] at hd2
      exact (((hd1.add hd2).sub_const 0).congr_deriv (by norm_num)).deriv
    have hμ0 : majorantMean φ ν 0 = -1 / 2 := by
      rw [majorantMean_apply, hσ0, hdφ0]; norm_num
    have hC0 : majorantScale φ ν 0 = Real.sqrt (2 * Real.pi) / 2 * Real.exp (1 / 8) := by
      rw [majorantScale_apply, hσ0, hφ0, hdφ0]
      simp only [one_pow, mul_one]
      rw [show -Real.log 2 + 1 / 2 * (1 / 2 : ℝ) ^ 2 = -Real.log 2 + 1 / 8 by ring,
        Real.exp_add, Real.exp_neg, Real.exp_log two_pos]
      ring
    have hrhs : posTailScale φ ν 0 2 1 *
        gaussDensity (posTailMean φ ν 0 2 1) (posTailSigma ν 0 1) (-1) =
        1 / 2 * Real.exp (-4) := by
      rw [posTail_gauss_eq φ (by rw [hν0]; norm_num) 2 one_pos (-1), gaussDensity_apply,
        hσ0, hμ0, hC0, Real.log_one]
      have hrt : Real.sqrt (2 * Real.pi) ≠ 0 :=
        (Real.sqrt_pos.mpr (by have := Real.pi_pos; positivity)).ne'
      simp only [one_pow, mul_one, mul_zero, add_zero]
      set e₁ : ℝ := -(1 - -1 / 2 : ℝ) ^ 2 / 2 + 1 / 2 * ((1 - -1 / 2) / 1 - (2 : ℝ) / 1) ^ 2
      set e₂ : ℝ := -((-1 : ℝ) - (-1 / 2 + 1 * (2 : ℝ) / 1)) ^ 2 / 2
      calc Real.sqrt (2 * Real.pi) / 2 * Real.exp (1 / 8) * Real.exp e₁ *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp e₂)
          = 1 / 2 * (Real.exp (1 / 8) * Real.exp e₁ * Real.exp e₂) := by
              field_simp [hrt]
        _ = 1 / 2 * Real.exp (1 / 8 + e₁ + e₂) := by rw [← Real.exp_add, ← Real.exp_add]
        _ = 1 / 2 * Real.exp (-4) := by congr 2; dsimp only [e₁, e₂]; norm_num
    rw [hlhs, hrhs]
    have he18 : Real.exp (-1 / 8 : ℝ) < 8 / 9 := by
      have h := Real.add_one_lt_exp (x := (1 / 8 : ℝ)) (by norm_num)
      have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 8 + 1) h
      rw [← Real.exp_neg] at hinv
      linarith [show ((1 / 8 + 1 : ℝ))⁻¹ = 8 / 9 by norm_num]
    have he4 : Real.exp (-4 : ℝ) < 1 / 9 := by
      have h := Real.add_one_lt_exp (x := (2 : ℝ)) (by norm_num)
      have hsq : (9 : ℝ) < Real.exp 4 := by
        calc (9 : ℝ) = (2 + 1) ^ 2 := by norm_num
          _ < (Real.exp 2) ^ 2 := pow_lt_pow_left₀ h (by norm_num) two_ne_zero
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 9) hsq
      rwa [← Real.exp_neg, show (9 : ℝ)⁻¹ = 1 / 9 by norm_num] at hinv
    linarith
  · set c : ℝ := 1 / 2 * Real.exp (-3 / 2) * (1 - Real.exp (-1 / 8))
    refine ⟨c, hc_pos, fun s _hs ↦ not_le.mpr ?_⟩
    have hsub : Set.Icc (-2 : ℝ) (-1) ⊆ (posTailCompact φ ν 0 2 c s)ᶜ := fun x hx hxK ↦ by
      rw [posTailCompact_def, mem_Icc] at hxK; linarith [hx.2, hxK.1]
    have hm2 : AEStronglyMeasurable (monomialFun 2) volume := by
      rw [monomialFun_def]; exact (continuous_pow 2).aestronglyMeasurable
    have hint : Integrable (fun x : ℝ ↦ funPosPart (monomialFun 2) x *
        envelopeGap φ β ν (dyadicTangencySeq 0 0) (hT 0) x) := by
      refine ((integrable_funPosPart_mul_piecewiseMajorant φ (hT 0)
        (fun r _ ↦ hν.2.1 r) hm2 (abs_monomialFun_le 2)).sub
        (integrable_funPosPart_mul_piecewiseMinorant hβ hν (hT 0)
          hm2 (abs_monomialFun_le 2))).congr
        (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply, envelopeGap_apply, mul_sub])
    have hge_c : ∀ x ∈ Set.Icc (-2 : ℝ) (-1),
        c ≤ funPosPart (monomialFun 2) x *
          envelopeGap φ β ν (dyadicTangencySeq 0 0) (hT 0) x := fun x hx ↦ by
      have heq0 : envelopeGap φ β ν (dyadicTangencySeq 0 0) (hT 0) x =
          envelopeGap φ β ν {0} (Finset.singleton_nonempty 0) x := by congr 1
      rw [heq0, funPosPart_apply, monomialFun_apply, max_eq_left (sq_nonneg x)]
      have hx2 : (1 : ℝ) ≤ x ^ 2 := by nlinarith [hx.1, hx.2]
      calc c = 1 * c := (one_mul c).symm
        _ ≤ x ^ 2 * envelopeGap φ β ν {0} (Finset.singleton_nonempty 0) x :=
            mul_le_mul hx2 (hc_bd x hx) hc_pos.le (sq_nonneg x)
    have hint_ge : c ≤ ∫ x in Set.Icc (-2 : ℝ) (-1),
        funPosPart (monomialFun 2) x *
          envelopeGap φ β ν (dyadicTangencySeq 0 0) (hT 0) x := by
      calc c = ∫ _x in Set.Icc (-2 : ℝ) (-1), c := by
            rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]; ring
        _ ≤ _ := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
            hint.integrableOn measurableSet_Icc hge_c
    have hmono_set : ∫ x in Set.Icc (-2 : ℝ) (-1),
        funPosPart (monomialFun 2) x *
          envelopeGap φ β ν (dyadicTangencySeq 0 0) (hT 0) x ≤
        ∫ x in (posTailCompact φ ν 0 2 c s)ᶜ,
          funPosPart (monomialFun 2) x *
            envelopeGap φ β ν (dyadicTangencySeq 0 0) (hT 0) x :=
      setIntegral_mono_set hint.integrableOn
        (ae_of_all _ fun x ↦ mul_nonneg (funPosPart_nonneg _ x)
          (envelopeGap_nonneg hβ hν _ _ x)) hsub.eventuallySubset
    linarith

end DiscrepancyCounterexamples

end Papers.arxiv_2512_01761
