module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Soen, "A Connection Between
   Learning to Reject and Bhattacharyya Divergences", arXiv:2505.05273 (v1),
   https://arxiv.org/abs/2505.05273. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05273.Classical

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Joint Ideal Distributions and Jensen Comparison of Density-Ratio Rejectors

Formalization of Section 3 and Appendices A–B
(`appendix/proof-joint-ideal-dr.tex`, `appendix/proof-relate-rej.tex`) of `arXiv:2505.05273v1`:
1. Closed-form exponential-tilting minimizer $Q^\star \in \triangle(\mathcal{X} \times \mathcal{Y})$
   of the joint KL-regularized rejection objective (`\label{eq:jointrejobj}` with
   $\mathsc{D} = \mathsc{KL}$), together with marginalization over $\mathcal{Y}$ and exact
   Radon–Nikodym derivative identification.
2. Jensen's inequality comparison between the marginal and joint ideal density ratios, partition
   functions $Z \le Z_{\mathrm{j}}$, and thresholded rejectors
   $r_{\mathrm{j}}^{\mathrm{(dr)}}(x; \tau') \le r^{\mathrm{(dr)}}(x; \tau)$ for
   $\tau' = (Z / Z_{\mathrm{j}}) \tau$.

## Main declarations

* `Papers.arxiv_2505_05273.jointKLObj`, `Papers.arxiv_2505_05273.jointPartition`,
  `Papers.arxiv_2505_05273.jointIdealDist`, `Papers.arxiv_2505_05273.jointIdealMarginal`,
  `Papers.arxiv_2505_05273.jointDensityRatio`, `Papers.arxiv_2505_05273.jointDRRejector`:
  joint KL-regularized variational problem, joint ideal distribution, marginalized density ratio,
  and joint density-ratio rejector.
* `Papers.arxiv_2505_05273.jointKLObj_min_le`, `Papers.arxiv_2505_05273.jointKLObj_eq_iff`,
  `Papers.arxiv_2505_05273.rnDeriv_jointIdealMarginal`: unique variational optimality of the
  joint ideal distribution and Radon–Nikodym identification of its $\mathcal{X}$-marginal.
* `Papers.arxiv_2505_05273.mul_marginalDensityRatio_le_mul_jointDensityRatio`,
  `Papers.arxiv_2505_05273.marginalPartition_le_jointPartition`,
  `Papers.arxiv_2505_05273.div_jointPartition_le_one`,
  `Papers.arxiv_2505_05273.jointDRRejector_le_marginalDRRejector`: Jensen comparison proving that
  the joint ideal density-ratio rejector is less aggressive than the marginal one.

## Source correspondence

* `sections/joint.tex` & `appendix/proof-joint-ideal-dr.tex`:
  `\label{thm:joint_ideal_dr}` (`jointKLObj_min_le`, `jointKLObj_eq_iff`,
  `rnDeriv_jointIdealMarginal`).
* `sections/joint.tex` & `appendix/proof-relate-rej.tex`:
  `\label{lem:relate_rej}` (`mul_marginalDensityRatio_le_mul_jointDensityRatio`,
  `marginalPartition_le_jointPartition`, `div_jointPartition_le_one`,
  `jointDRRejector_le_marginalDRRejector`).

## Formalization Notes

None in Section 3 or Appendices A–B.
-/

@[expose] public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2505_05273

/-! ### 1. Joint KL-Regularized Ideal Distribution -/

section JointIdealDR

variable {X Y Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Joint KL-regularized ideal distribution objective (Eq. 7 of `arXiv:2505.05273v1` with
$\mathsc{D} = \mathsc{KL}$):
$\mathbb{E}_{(X, Y) \sim Q}[\ell(Y, h(X))] + \lambda\,\mathrm{KL}(Q \Vert P)$. -/
noncomputable def jointKLObj (P : Measure (X × Y)) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (lam : ℝ) (Q : Measure (X × Y)) : ℝ :=
  ∫ z : X × Y, ℓ z.2 (h z.1) ∂Q + lam * (InformationTheory.klDiv Q P).toReal

theorem jointKLObj_def (P : Measure (X × Y)) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (lam : ℝ) (Q : Measure (X × Y)) :
    jointKLObj P ℓ h lam Q =
      ∫ z : X × Y, ℓ z.2 (h z.1) ∂Q + lam * (InformationTheory.klDiv Q P).toReal := rfl

/-- Partition function $Z_{\mathrm{j}} = \mathbb{E}_{(X, Y) \sim P}[\exp(-\ell(Y, h(X))/\lambda)]$
of the joint KL-regularized ideal distribution. -/
noncomputable def jointPartition (P : Measure (X × Y)) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (lam : ℝ) : ℝ :=
  ∫ z : X × Y, Real.exp (-ℓ z.2 (h z.1) / lam) ∂P

theorem jointPartition_def (P : Measure (X × Y)) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (lam : ℝ) :
    jointPartition P ℓ h lam = ∫ z : X × Y, Real.exp (-ℓ z.2 (h z.1) / lam) ∂P := rfl

/-- Joint ideal distribution $Q^\star \in \triangle(\mathcal{X} \times \mathcal{Y})$, realized as
$P.\mathrm{tilted}((x, y) \mapsto -\ell(y, h(x)) / \lambda)$. -/
noncomputable def jointIdealDist (P : Measure (X × Y)) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (lam : ℝ) : Measure (X × Y) :=
  P.tilted (fun z : X × Y ↦ -ℓ z.2 (h z.1) / lam)

theorem jointIdealDist_def (P : Measure (X × Y)) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (lam : ℝ) :
    jointIdealDist P ℓ h lam = P.tilted (fun z : X × Y ↦ -ℓ z.2 (h z.1) / lam) := rfl

/-- Marginalized joint ideal distribution $Q_{\mathrm{j}} = (Q^\star)_{\mathrm{x}} \in
\triangle(\mathcal{X})$ obtained by integrating out $\mathcal{Y}$. -/
noncomputable def jointIdealMarginal (P : Measure (X × Y)) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (lam : ℝ) : Measure X :=
  (jointIdealDist P ℓ h lam).fst

theorem jointIdealMarginal_def (P : Measure (X × Y)) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (lam : ℝ) :
    jointIdealMarginal P ℓ h lam = (jointIdealDist P ℓ h lam).fst := rfl

/-- Optimal joint density ratio (Eq. 9 of `arXiv:2505.05273v1`):
$\rho_{\mathrm{j}}(x) = Z_{\mathrm{j}}^{-1}
\mathbb{E}_{Y \sim \eta^\star(x)}[\exp(-\ell(Y, h(x)) / \lambda)]$. -/
noncomputable def jointDensityRatio [Fintype Y] (P_x : Measure X) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (ηStar : X → PMF Y) (lam : ℝ) (x : X) : ℝ :=
  (jointPartition (jointMeasure P_x ηStar) ℓ h lam)⁻¹ *
    ∑ y : Y, (ηStar x y).toReal * Real.exp (-ℓ y (h x) / lam)

theorem jointDensityRatio_def [Fintype Y] (P_x : Measure X) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (ηStar : X → PMF Y) (lam : ℝ) (x : X) :
    jointDensityRatio P_x ℓ h ηStar lam x =
      (jointPartition (jointMeasure P_x ηStar) ℓ h lam)⁻¹ *
        ∑ y : Y, (ηStar x y).toReal * Real.exp (-ℓ y (h x) / lam) := rfl

/-- Joint density-ratio rejector
$r_{\mathrm{j}}^{\mathrm{(dr)}}(x; \tau) = \llbracket \rho_{\mathrm{j}}(x) \le \tau \rrbracket$. -/
noncomputable def jointDRRejector [Fintype Y] (P_x : Measure X) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (ηStar : X → PMF Y) (lam τ : ℝ) : X → Bool :=
  thresholdRejector (jointDensityRatio P_x ℓ h ηStar lam) τ

theorem jointDRRejector_def [Fintype Y] (P_x : Measure X) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (ηStar : X → PMF Y) (lam τ : ℝ) :
    jointDRRejector P_x ℓ h ηStar lam τ =
      thresholdRejector (jointDensityRatio P_x ℓ h ηStar lam) τ := rfl

section Properties

private lemma measurable_prod_loss [Finite Y] [MeasurableSingletonClass Y]
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ : ∀ y, Measurable fun x ↦ ℓ y (h x)) :
    Measurable fun z : X × Y ↦ ℓ z.2 (h z.1) := by
  classical
  let _ := Fintype.ofFinite Y
  have heq : (fun z : X × Y ↦ ℓ z.2 (h z.1)) =
      fun z ↦ ∑ y : Y, if z.2 = y then ℓ y (h z.1) else 0 := by
    ext ⟨x, y⟩; simp
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun y _ ↦
    Measurable.ite (measurable_snd (measurableSet_singleton y))
      ((hℓ y).comp measurable_fst) measurable_const

private lemma mul_exp_neg_div_le {u lam : ℝ} (hlam : 0 < lam) :
    u * Real.exp (-u / lam) ≤ lam := by
  have h1 : u / lam ≤ Real.exp (u / lam) := by
    linarith [Real.add_one_le_exp (u / lam)]
  have hexp_pos : 0 < Real.exp (u / lam) := Real.exp_pos _
  have hmul : (u / lam) * Real.exp (-u / lam) ≤ 1 := by
    rw [neg_div, Real.exp_neg]
    calc
      (u / lam) * (Real.exp (u / lam))⁻¹ ≤ Real.exp (u / lam) * (Real.exp (u / lam))⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hexp_pos.le)
      _ = 1 := mul_inv_cancel₀ hexp_pos.ne'
  calc
    u * Real.exp (-u / lam) = lam * ((u / lam) * Real.exp (-u / lam)) := by
      field_simp [hlam.ne']
    _ ≤ lam * 1 := mul_le_mul_of_nonneg_left hmul hlam.le
    _ = lam := mul_one lam

/-- Integrability of $(x, y) \mapsto \exp(-\ell(y, h(x)) / \lambda)$ under a joint probability
measure $P$. -/
theorem integrable_exp_neg_loss_div {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : Measurable fun z : X × Y ↦ ℓ z.2 (h z.1)) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun z : X × Y ↦ Real.exp (-ℓ z.2 (h z.1) / lam)) P := by
  refine Integrable.of_bound
    ((Real.measurable_exp.comp (hℓ_meas.neg.div_const lam)).aestronglyMeasurable (μ := P)) 1
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hℓ_nn z.2 (h z.1))) hlam.le

/-- Strict positivity $0 < Z_{\mathrm{j}}$ of the joint partition function. -/
theorem jointPartition_pos {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : Measurable fun z : X × Y ↦ ℓ z.2 (h z.1)) {lam : ℝ} (hlam : 0 < lam) :
    0 < jointPartition P ℓ h lam := by
  rw [jointPartition_def]
  exact integral_exp_pos (integrable_exp_neg_loss_div (P := P) hℓ_nn hℓ_meas hlam)

/-- The joint ideal distribution $Q^\star \in \triangle(\mathcal{X} \times \mathcal{Y})$ is a
probability measure. -/
theorem isProbabilityMeasure_jointIdealDist {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : Measurable fun z : X × Y ↦ ℓ z.2 (h z.1)) {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (jointIdealDist P ℓ h lam) :=
  isProbabilityMeasure_tilted (integrable_exp_neg_loss_div (P := P) hℓ_nn hℓ_meas hlam)

/-- Loss integrability under the joint ideal distribution $Q^\star$. -/
theorem integrable_loss_jointIdealDist {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : Measurable fun z : X × Y ↦ ℓ z.2 (h z.1)) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun z : X × Y ↦ ℓ z.2 (h z.1)) (jointIdealDist P ℓ h lam) := by
  have hexp := integrable_exp_neg_loss_div (P := P) hℓ_nn hℓ_meas hlam
  rw [jointIdealDist_def, integrable_tilted_iff hexp]
  refine Integrable.of_bound
    (((Real.measurable_exp.comp (hℓ_meas.neg.div_const lam)).smul hℓ_meas).aestronglyMeasurable
      (μ := P))
    lam (ae_of_all _ fun z ↦ ?_)
  rw [smul_eq_mul, mul_comm, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (hℓ_nn z.2 (h z.1)) (Real.exp_pos _).le)]
  exact mul_exp_neg_div_le hlam

/-- Relative entropy $\mathrm{KL}(Q^\star \Vert P)$ is finite. -/
theorem klDiv_jointIdealDist_ne_top {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : Measurable fun z : X × Y ↦ ℓ z.2 (h z.1)) {lam : ℝ} (hlam : 0 < lam) :
    InformationTheory.klDiv (jointIdealDist P ℓ h lam) P ≠ ∞ := by
  have hprob : IsProbabilityMeasure (jointIdealDist P ℓ h lam) :=
    isProbabilityMeasure_jointIdealDist hℓ_nn hℓ_meas hlam
  have hexp := integrable_exp_neg_loss_div (P := P) hℓ_nn hℓ_meas hlam
  have hac : jointIdealDist P ℓ h lam ≪ P := tilted_absolutelyContinuous P _
  have h_int_f : Integrable (fun z : X × Y ↦ -ℓ z.2 (h z.1) / lam) (jointIdealDist P ℓ h lam) := by
    have hl := integrable_loss_jointIdealDist (P := P) hℓ_nn hℓ_meas hlam
    simpa [div_eq_mul_inv, neg_mul] using (hl.neg.div_const lam)
  exact klDiv_ne_top hac
    ((integrable_congr (hac.ae_le (log_rnDeriv_tilted_left_self hexp))).mpr
      (h_int_f.sub (integrable_const _)))

/-- Exact variational identity for the joint KL-regularized rejection objective:
$\mathbb{E}_Q[\ell] + \lambda\,\mathrm{KL}(Q \Vert P) =
\lambda\,\mathrm{KL}(Q \Vert Q^\star) - \lambda \log Z_{\mathrm{j}}$. -/
theorem jointKLObj_variational_eq {P Q : Measure (X × Y)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : Measurable fun z : X × Y ↦ ℓ z.2 (h z.1)) {lam : ℝ} (hlam : 0 < lam)
    (hkl : InformationTheory.klDiv Q P ≠ ∞)
    (hintQ : Integrable (fun z : X × Y ↦ ℓ z.2 (h z.1)) Q) :
    jointKLObj P ℓ h lam Q =
      lam * (InformationTheory.klDiv Q (jointIdealDist P ℓ h lam)).toReal -
        lam * Real.log (jointPartition P ℓ h lam) := by
  have hprob : IsProbabilityMeasure (jointIdealDist P ℓ h lam) :=
    isProbabilityMeasure_jointIdealDist hℓ_nn hℓ_meas hlam
  have hexp := integrable_exp_neg_loss_div (P := P) hℓ_nn hℓ_meas hlam
  obtain ⟨hQP, hllr⟩ := klDiv_ne_top_iff.mp hkl
  have hQ_tilt : Q ≪ jointIdealDist P ℓ h lam := hQP.trans (absolutelyContinuous_tilted hexp)
  have hfQ : Integrable (fun z : X × Y ↦ -ℓ z.2 (h z.1) / lam) Q := hintQ.neg.div_const lam
  have hid := integral_llr_tilted_right hQP hfQ hexp hllr
  rw [← jointIdealDist_def,
    ← toReal_klDiv_of_measure_eq hQ_tilt (by simp),
    ← toReal_klDiv_of_measure_eq hQP (by simp)] at hid
  have hint_div : ∫ z : X × Y, -ℓ z.2 (h z.1) / lam ∂Q =
      -(∫ z : X × Y, ℓ z.2 (h z.1) ∂Q) / lam := by
    rw [integral_div, integral_neg]
  rw [hint_div] at hid
  rw [jointKLObj_def, jointPartition_def, hid]
  field_simp [hlam.ne']
  ring

/-- **Theorem 4 (`\label{thm:joint_ideal_dr}`, variational optimality)**: for $\lambda > 0$ and
nonnegative measurable loss $\ell$, $Q^\star = \mathrm{jointIdealDist}$ globally minimizes
`jointKLObj P ℓ h lam` over all joint probability measures $Q$ with finite
$\mathrm{KL}(Q \Vert P)$ and $Q$-integrable loss. -/
theorem jointKLObj_min_le {P Q : Measure (X × Y)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : Measurable fun z : X × Y ↦ ℓ z.2 (h z.1)) {lam : ℝ} (hlam : 0 < lam)
    (hkl : InformationTheory.klDiv Q P ≠ ∞)
    (hintQ : Integrable (fun z : X × Y ↦ ℓ z.2 (h z.1)) Q) :
    jointKLObj P ℓ h lam (jointIdealDist P ℓ h lam) ≤ jointKLObj P ℓ h lam Q := by
  have hprob : IsProbabilityMeasure (jointIdealDist P ℓ h lam) :=
    isProbabilityMeasure_jointIdealDist hℓ_nn hℓ_meas hlam
  rw [jointKLObj_variational_eq hℓ_nn hℓ_meas hlam
      (klDiv_jointIdealDist_ne_top hℓ_nn hℓ_meas hlam)
      (integrable_loss_jointIdealDist hℓ_nn hℓ_meas hlam),
    jointKLObj_variational_eq hℓ_nn hℓ_meas hlam hkl hintQ,
    klDiv_self, ENNReal.toReal_zero, mul_zero]
  have hnonneg :
      0 ≤ lam * (InformationTheory.klDiv Q (jointIdealDist P ℓ h lam)).toReal :=
    mul_nonneg hlam.le ENNReal.toReal_nonneg
  linarith

/-- Uniqueness of the joint KL-regularized minimizer: a feasible joint probability measure $Q$
attains the optimal objective value if and only if $Q = Q^\star$. -/
theorem jointKLObj_eq_iff {P Q : Measure (X × Y)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : Measurable fun z : X × Y ↦ ℓ z.2 (h z.1)) {lam : ℝ} (hlam : 0 < lam)
    (hkl : InformationTheory.klDiv Q P ≠ ∞)
    (hintQ : Integrable (fun z : X × Y ↦ ℓ z.2 (h z.1)) Q) :
    jointKLObj P ℓ h lam Q = jointKLObj P ℓ h lam (jointIdealDist P ℓ h lam) ↔
      Q = jointIdealDist P ℓ h lam := by
  have hprob : IsProbabilityMeasure (jointIdealDist P ℓ h lam) :=
    isProbabilityMeasure_jointIdealDist hℓ_nn hℓ_meas hlam
  have hexp := integrable_exp_neg_loss_div (P := P) hℓ_nn hℓ_meas hlam
  have hkl_tilt : InformationTheory.klDiv Q (jointIdealDist P ℓ h lam) ≠ ∞ := by
    obtain ⟨hQP, hllr⟩ := klDiv_ne_top_iff.mp hkl
    exact klDiv_ne_top (hQP.trans (absolutelyContinuous_tilted hexp))
      (integrable_llr_tilted_right hQP (hintQ.neg.div_const lam) hllr hexp)
  rw [jointKLObj_variational_eq hℓ_nn hℓ_meas hlam hkl hintQ,
    jointKLObj_variational_eq hℓ_nn hℓ_meas hlam
      (klDiv_jointIdealDist_ne_top hℓ_nn hℓ_meas hlam)
      (integrable_loss_jointIdealDist hℓ_nn hℓ_meas hlam),
    klDiv_self, ENNReal.toReal_zero, mul_zero, sub_left_inj, mul_eq_zero,
    ENNReal.toReal_eq_zero_iff]
  simp only [hlam.ne', false_or, hkl_tilt, or_false, klDiv_eq_zero_iff]

section Disintegration

variable [Fintype Y] [MeasurableSingletonClass Y]

/-- Disintegrated formula for the joint partition function under `jointMeasure P_x ηStar`:
$Z_{\mathrm{j}} = \mathbb{E}_{X \sim P_{\mathrm{x}}}[\mathbb{E}_{Y \sim \eta^\star(X)}
[\exp(-\ell(Y, h(X)) / \lambda)]]$. -/
theorem jointPartition_jointMeasure_eq {P_x : Measure X} [IsProbabilityMeasure P_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : ∀ y, Measurable fun x ↦ ℓ y (h x)) {lam : ℝ} (hlam : 0 < lam) :
    jointPartition (jointMeasure P_x ηStar) ℓ h lam =
      ∫ x : X, ∑ y : Y, (ηStar x y).toReal * Real.exp (-ℓ y (h x) / lam) ∂P_x := by
  have hprob : IsProbabilityMeasure (jointMeasure P_x ηStar) :=
    isProbabilityMeasure_jointMeasure P_x hη
  have hm := measurable_prod_loss hℓ_meas
  have hdis := integral_jointMeasure hη
    (Real.measurable_exp.comp (hm.neg.div_const lam))
    (integrable_exp_neg_loss_div (P := jointMeasure P_x ηStar) hℓ_nn hm hlam)
  simpa only [jointPartition_def, Function.comp_apply, Pi.neg_apply] using hdis

/-- **Theorem 4**: the
$\mathcal{X}$-marginal $Q_{\mathrm{j}} = (Q^\star)_{\mathrm{x}}$ of the joint ideal
distribution equals $P_{\mathrm{x}}$ weighted by $\rho_{\mathrm{j}}(x)$. -/
theorem jointIdealMarginal_eq_withDensity {P_x : Measure X} [IsProbabilityMeasure P_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : ∀ y, Measurable fun x ↦ ℓ y (h x)) {lam : ℝ} (hlam : 0 < lam) :
    jointIdealMarginal (jointMeasure P_x ηStar) ℓ h lam =
      P_x.withDensity (fun x ↦ ENNReal.ofReal (jointDensityRatio P_x ℓ h ηStar lam x)) := by
  classical
  have hprob : IsProbabilityMeasure (jointMeasure P_x ηStar) :=
    isProbabilityMeasure_jointMeasure P_x hη
  have hm := measurable_prod_loss hℓ_meas
  have hprob_ideal : IsProbabilityMeasure (jointIdealDist (jointMeasure P_x ηStar) ℓ h lam) :=
    isProbabilityMeasure_jointIdealDist hℓ_nn hm hlam
  have hZj_pos : 0 < jointPartition (jointMeasure P_x ηStar) ℓ h lam :=
    jointPartition_pos (P := jointMeasure P_x ηStar) hℓ_nn hm hlam
  have hac : jointIdealDist (jointMeasure P_x ηStar) ℓ h lam ≪ jointMeasure P_x ηStar :=
    tilted_absolutelyContinuous _ _
  have hrn : (jointIdealDist (jointMeasure P_x ηStar) ℓ h lam).rnDeriv (jointMeasure P_x ηStar)
      =ᵐ[jointMeasure P_x ηStar] fun z : X × Y ↦
        ENNReal.ofReal ((jointPartition (jointMeasure P_x ηStar) ℓ h lam)⁻¹ *
          Real.exp (-ℓ z.2 (h z.1) / lam)) := by
    filter_upwards [rnDeriv_tilted_left (jointMeasure P_x ηStar)
      (ν := jointMeasure P_x ηStar) (hm.neg.div_const lam).aemeasurable,
      Measure.rnDeriv_self (jointMeasure P_x ηStar)] with z hz hself
    dsimp only [Pi.neg_apply, Pi.one_apply] at hz hself
    rw [jointIdealDist_def, hz, hself, mul_one, jointPartition_def, div_eq_mul_inv, mul_comm]
  have heta_meas : ∀ y : Y, Measurable fun x : X ↦ ηStar x y := by
    intro y
    have hsing : Measurable fun x : X ↦ (ηStar x).toMeasure {y} :=
      (Measure.measurable_coe (measurableSet_singleton y)).comp hη
    convert hsing using 1
    ext x
    exact ((ηStar x).toMeasure_apply_singleton y (measurableSet_singleton y)).symm
  have hpair : ∀ x : X, Measurable fun y : Y ↦ (x, y) :=
    fun _ ↦ measurable_const.prodMk measurable_id
  have hfiber_meas : Measurable fun x : X ↦ (ηStar x).toMeasure.map (fun y : Y ↦ (x, y)) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have h1 : (fun x : X ↦ ((ηStar x).toMeasure.map (fun y : Y ↦ (x, y))) s) =
        fun x : X ↦ ∑ y : Y, if (x, y) ∈ s then ηStar x y else 0 := by
      ext x
      rw [Measure.map_apply (hpair x) hs, (ηStar x).toMeasure_apply ((hpair x) hs), tsum_fintype]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : (x, y) ∈ s <;> simp [hxy]
    rw [h1]
    refine Finset.measurable_sum Finset.univ fun y _ ↦ ?_
    exact Measurable.ite ((measurable_id.prodMk measurable_const) hs) (heta_meas y) measurable_const
  ext s hs
  rw [jointIdealMarginal_def, Measure.fst_apply hs, withDensity_apply _ hs,
    ← Measure.setLIntegral_rnDeriv hac (Prod.fst ⁻¹' s),
    lintegral_congr_ae (hrn.filter_mono (ae_restrict_le (s := Prod.fst ⁻¹' s))),
    ← lintegral_indicator (measurable_fst hs), ← lintegral_indicator hs,
    jointMeasure_def, Measure.lintegral_bind hfiber_meas.aemeasurable]
  · refine lintegral_congr fun x ↦ ?_
    rw [lintegral_map _ (hpair x), lintegral_fintype]
    · by_cases hxs : x ∈ s
      · have hpre : ∀ y : Y, (x, y) ∈ Prod.fst ⁻¹' s := fun _ ↦ hxs
        simp_rw [Set.indicator_of_mem (hpre _), Set.indicator_of_mem hxs,
          (ηStar x).toMeasure_apply_singleton _ (measurableSet_singleton _), mul_comm]
        rw [jointDensityRatio_def,
          ENNReal.ofReal_mul (inv_nonneg.2 hZj_pos.le),
          ENNReal.ofReal_sum_of_nonneg (fun y _ ↦
            mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← jointMeasure_def, mul_comm (Real.exp _),
          ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal ((ηStar x).apply_ne_top y),
          ENNReal.ofReal_mul (inv_nonneg.2 hZj_pos.le), mul_left_comm]
      · have hpre : ∀ y : Y, (x, y) ∉ Prod.fst ⁻¹' s := fun _ ↦ hxs
        simp [Set.indicator_of_notMem (hpre _), Set.indicator_of_notMem hxs]
    · exact (ENNReal.measurable_ofReal.comp (measurable_const.mul
        (Real.measurable_exp.comp (hm.neg.div_const lam)))).indicator (measurable_fst hs)
  · exact ((ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Real.measurable_exp.comp (hm.neg.div_const lam)))).indicator
      (measurable_fst hs)).aemeasurable

/-- **Theorem 4**: the
$\mathcal{X}$-marginal $Q_{\mathrm{j}} = (Q^\star)_{\mathrm{x}}$ of the joint ideal
distribution has Radon–Nikodym derivative
$\frac{\mathrm{d}Q_{\mathrm{j}}}{\mathrm{d}P_{\mathrm{x}}}(x) = \rho_{\mathrm{j}}(x)$
$P_{\mathrm{x}}$-a.e. -/
theorem rnDeriv_jointIdealMarginal {P_x : Measure X} [IsProbabilityMeasure P_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : ∀ y, Measurable fun x ↦ ℓ y (h x)) {lam : ℝ} (hlam : 0 < lam) :
    (jointIdealMarginal (jointMeasure P_x ηStar) ℓ h lam).rnDeriv P_x =ᵐ[P_x]
      fun x ↦ ENNReal.ofReal (jointDensityRatio P_x ℓ h ηStar lam x) := by
  have heta_meas : ∀ y : Y, Measurable fun x : X ↦ ηStar x y := by
    intro y
    have hsing : Measurable fun x : X ↦ (ηStar x).toMeasure {y} :=
      (Measure.measurable_coe (measurableSet_singleton y)).comp hη
    convert hsing using 1
    ext x
    exact ((ηStar x).toMeasure_apply_singleton y (measurableSet_singleton y)).symm
  have hmeas_dens : Measurable fun x : X ↦
      ENNReal.ofReal (jointDensityRatio P_x ℓ h ηStar lam x) := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
    refine Finset.measurable_sum Finset.univ fun y _ ↦ ?_
    exact (ENNReal.measurable_toReal.comp (heta_meas y)).mul
      (Real.measurable_exp.comp ((hℓ_meas y).neg.div_const lam))
  rw [jointIdealMarginal_eq_withDensity hη hℓ_nn hℓ_meas hlam]
  exact Measure.rnDeriv_withDensity P_x hmeas_dens

end Disintegration

/-! ### 2. Jensen Comparison Between Marginal and Joint Rejectors -/

section JensenComparison

variable [Fintype Y]

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- Pointwise conditional Jensen inequality:
$\exp(-\mathbb{E}_{Y \sim \eta^\star(x)}[\ell(Y, h(x))] / \lambda) \le
\mathbb{E}_{Y \sim \eta^\star(x)}[\exp(-\ell(Y, h(x)) / \lambda)]$. -/
theorem exp_neg_condRisk_div_le (ℓ : Y → Y' → ℝ) (h : X → Y') (ηStar : X → PMF Y)
    (lam : ℝ) (x : X) :
    Real.exp (-condRisk ℓ h ηStar x / lam) ≤
      ∑ y : Y, (ηStar x y).toReal * Real.exp (-ℓ y (h x) / lam) := by
  have hsum_enn : ∑ y : Y, ηStar x y = 1 := by
    simpa [tsum_fintype] using (ηStar x).tsum_coe
  have hsum1 : ∑ y : Y, (ηStar x y).toReal = 1 := by
    have hreal := congrArg ENNReal.toReal hsum_enn
    rwa [ENNReal.toReal_sum (fun y _ ↦ (ηStar x).apply_ne_top y), ENNReal.toReal_one] at hreal
  have hcomb : ∑ y : Y, (ηStar x y).toReal * (-ℓ y (h x) / lam) =
      -condRisk ℓ h ηStar x / lam := by
    rw [condRisk_def, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hj := ConvexOn.map_sum_le convexOn_exp (t := Finset.univ)
    (w := fun y ↦ (ηStar x y).toReal) (p := fun y ↦ -ℓ y (h x) / lam)
    (fun _ _ ↦ ENNReal.toReal_nonneg) hsum1 (fun _ _ ↦ Set.mem_univ _)
  simp_rw [smul_eq_mul] at hj
  rwa [hcomb] at hj

/-- **Lemma 1**:
$Z \cdot \rho(x) \le Z_{\mathrm{j}} \cdot \rho_{\mathrm{j}}(x)$ for every $x \in \mathcal{X}$. -/
theorem mul_marginalDensityRatio_le_mul_jointDensityRatio [MeasurableSingletonClass Y]
    {P_x : Measure X} [IsProbabilityMeasure P_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : ∀ y, Measurable fun x ↦ ℓ y (h x)) {lam : ℝ} (hlam : 0 < lam) (x : X) :
    marginalPartition P_x ℓ h ηStar lam * marginalDensityRatio P_x ℓ h ηStar lam x ≤
      jointPartition (jointMeasure P_x ηStar) ℓ h lam *
        jointDensityRatio P_x ℓ h ηStar lam x := by
  have hprob : IsProbabilityMeasure (jointMeasure P_x ηStar) :=
    isProbabilityMeasure_jointMeasure P_x hη
  have hZ : 0 < marginalPartition P_x ℓ h ηStar lam :=
    marginalPartition_pos (P_x := P_x) hη hℓ_nn hℓ_meas hlam
  have hZj : 0 < jointPartition (jointMeasure P_x ηStar) ℓ h lam :=
    jointPartition_pos (P := jointMeasure P_x ηStar) hℓ_nn (measurable_prod_loss hℓ_meas) hlam
  rw [marginalDensityRatio_def, jointDensityRatio_def,
    mul_inv_cancel_left₀ hZ.ne', mul_inv_cancel_left₀ hZj.ne']
  exact exp_neg_condRisk_div_le ℓ h ηStar lam x

/-- Partition-function inequality $Z \le Z_{\mathrm{j}}$ from Jensen's inequality. -/
theorem marginalPartition_le_jointPartition [MeasurableSingletonClass Y]
    {P_x : Measure X} [IsProbabilityMeasure P_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : ∀ y, Measurable fun x ↦ ℓ y (h x)) {lam : ℝ} (hlam : 0 < lam) :
    marginalPartition P_x ℓ h ηStar lam ≤ jointPartition (jointMeasure P_x ηStar) ℓ h lam := by
  rw [marginalPartition_def, jointPartition_jointMeasure_eq hη hℓ_nn hℓ_meas hlam]
  have hη_meas : ∀ y : Y, Measurable fun x : X ↦ ηStar x y := by
    intro y
    have hsing : Measurable fun x : X ↦ (ηStar x).toMeasure {y} :=
      (Measure.measurable_coe (measurableSet_singleton y)).comp hη
    convert hsing using 1
    ext x
    exact ((ηStar x).toMeasure_apply_singleton y (measurableSet_singleton y)).symm
  have hint_rhs : Integrable
      (fun x : X ↦ ∑ y : Y, (ηStar x y).toReal * Real.exp (-ℓ y (h x) / lam)) P_x := by
    refine Integrable.of_bound
      ((Finset.measurable_sum Finset.univ fun y _ ↦
        (ENNReal.measurable_toReal.comp (hη_meas y)).mul
          (Real.measurable_exp.comp ((hℓ_meas y).neg.div_const lam))).aestronglyMeasurable
        (μ := P_x))
      1 (ae_of_all _ fun x ↦ ?_)
    have hnonneg : 0 ≤ ∑ y : Y, (ηStar x y).toReal * Real.exp (-ℓ y (h x) / lam) :=
      Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
    have hle1 : ∑ y : Y, (ηStar x y).toReal * Real.exp (-ℓ y (h x) / lam) ≤ 1 := by
      calc
        ∑ y : Y, (ηStar x y).toReal * Real.exp (-ℓ y (h x) / lam)
          ≤ ∑ y : Y, (ηStar x y).toReal * 1 := by
            refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            exact Real.exp_le_one_iff.2
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hℓ_nn y (h x))) hlam.le)
        _ = ∑ y : Y, (ηStar x y).toReal := by simp
        _ = 1 := by
            have hsum_enn : ∑ y : Y, ηStar x y = 1 := by
              simpa [tsum_fintype] using (ηStar x).tsum_coe
            have hreal := congrArg ENNReal.toReal hsum_enn
            rwa [ENNReal.toReal_sum (fun y _ ↦ (ηStar x).apply_ne_top y),
              ENNReal.toReal_one] at hreal
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact hle1
  exact integral_mono (integrable_exp_neg_condRisk_div (P_x := P_x) hη hℓ_nn hℓ_meas hlam)
    hint_rhs (exp_neg_condRisk_div_le ℓ h ηStar lam)

/-- Ratio bound $Z / Z_{\mathrm{j}} \le 1$. -/
theorem div_jointPartition_le_one [MeasurableSingletonClass Y]
    {P_x : Measure X} [IsProbabilityMeasure P_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : ∀ y, Measurable fun x ↦ ℓ y (h x)) {lam : ℝ} (hlam : 0 < lam) :
    marginalPartition P_x ℓ h ηStar lam / jointPartition (jointMeasure P_x ηStar) ℓ h lam ≤ 1 := by
  have hprob : IsProbabilityMeasure (jointMeasure P_x ηStar) :=
    isProbabilityMeasure_jointMeasure P_x hη
  have hZj : 0 < jointPartition (jointMeasure P_x ηStar) ℓ h lam :=
    jointPartition_pos (P := jointMeasure P_x ηStar) hℓ_nn (measurable_prod_loss hℓ_meas) hlam
  exact (div_le_one hZj).2 (marginalPartition_le_jointPartition hη hℓ_nn hℓ_meas hlam)

/-- **Lemma 1**: for
$\tau' = (Z / Z_{\mathrm{j}})\,\tau$, the joint ideal density-ratio rejector is pointwise less
aggressive than the marginal one:
$r_{\mathrm{j}}^{\mathrm{(dr)}}(x; \tau') \le r^{\mathrm{(dr)}}(x; \tau)$ for all
$x \in \mathcal{X}$. -/
theorem jointDRRejector_le_marginalDRRejector [MeasurableSingletonClass Y]
    {P_x : Measure X} [IsProbabilityMeasure P_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : ∀ y, Measurable fun x ↦ ℓ y (h x)) {lam : ℝ} (hlam : 0 < lam) (τ : ℝ) (x : X) :
    jointDRRejector P_x ℓ h ηStar lam
        ((marginalPartition P_x ℓ h ηStar lam /
          jointPartition (jointMeasure P_x ηStar) ℓ h lam) * τ) x ≤
      marginalDRRejector P_x ℓ h ηStar lam τ x := by
  have hprob : IsProbabilityMeasure (jointMeasure P_x ηStar) :=
    isProbabilityMeasure_jointMeasure P_x hη
  have hZ : 0 < marginalPartition P_x ℓ h ηStar lam :=
    marginalPartition_pos (P_x := P_x) hη hℓ_nn hℓ_meas hlam
  have hZj : 0 < jointPartition (jointMeasure P_x ηStar) ℓ h lam :=
    jointPartition_pos (P := jointMeasure P_x ηStar) hℓ_nn (measurable_prod_loss hℓ_meas) hlam
  rw [Bool.le_iff_imp]
  intro hrej
  rw [jointDRRejector_def, thresholdRejector_eq_true] at hrej
  rw [marginalDRRejector_def, thresholdRejector_eq_true]
  have h1 : jointPartition (jointMeasure P_x ηStar) ℓ h lam *
      jointDensityRatio P_x ℓ h ηStar lam x ≤
      marginalPartition P_x ℓ h ηStar lam * τ := by
    calc
      jointPartition (jointMeasure P_x ηStar) ℓ h lam *
          jointDensityRatio P_x ℓ h ηStar lam x
        ≤ jointPartition (jointMeasure P_x ηStar) ℓ h lam *
            ((marginalPartition P_x ℓ h ηStar lam /
              jointPartition (jointMeasure P_x ηStar) ℓ h lam) * τ) :=
          mul_le_mul_of_nonneg_left hrej hZj.le
      _ = marginalPartition P_x ℓ h ηStar lam * τ := by
          field_simp [hZj.ne']
  have h2 : marginalPartition P_x ℓ h ηStar lam * marginalDensityRatio P_x ℓ h ηStar lam x ≤
      marginalPartition P_x ℓ h ηStar lam * τ :=
    (mul_marginalDensityRatio_le_mul_jointDensityRatio hη hℓ_nn hℓ_meas hlam x).trans h1
  exact (mul_le_mul_iff_of_pos_left hZ).1 h2

end JensenComparison

end Properties

end JointIdealDR

end Papers.arxiv_2505_05273
