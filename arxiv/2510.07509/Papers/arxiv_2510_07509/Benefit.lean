module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyu Bell Pan, Damon L. Woodard,
   "Efficient Generalization via Multimodal Co-Training under Data Scarcity and Distribution
   Shift", arXiv:2510.07509 (v1), https://arxiv.org/abs/2510.07509. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07509.Assumptions
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Tactic

/-!
# Unlabeled Co-Training Benefit and Generalization Bound RHS (`arXiv:2510.07509v1`)

Formalization of the unlabeled co-training benefit $\Gamma$ and Proposition 3.6
(`\label{prop:gamma}`, compiled lines 291–315), together with the right-hand side
`generalizationBoundRHS` of the Theorem 3.7 (`\label{theo2}`) PAC generalization bound, from
Tianyu Bell Pan and Damon L. Woodard, *Efficient Generalization via Multimodal Co-Training under
Data Scarcity and Distribution Shift*, `arXiv:2510.07509v1`.

## Main declarations

- `Papers.«arxiv-2510.07509».unlabeledFraction`: unlabeled sample proportion
  $\eta = N_U / (N_L + N_U)$.
- `Papers.«arxiv-2510.07509».unlabeledBenefit`,
  `Papers.«arxiv-2510.07509».coTrainingBenefit`: co-training unlabeled benefit term
  $\Gamma(\eta, d, \mathrm{indep}) = c_\Gamma \eta (1 - d)\,\mathrm{indep}$.
- `Papers.«arxiv-2510.07509».unlabeledBenefit_nonneg`,
  `Papers.«arxiv-2510.07509».coTrainingBenefit_nonneg`,
  `Papers.«arxiv-2510.07509».hasDerivAt_unlabeledBenefit_frac`,
  `Papers.«arxiv-2510.07509».hasDerivAt_unlabeledBenefit_disagreement`,
  `Papers.«arxiv-2510.07509».hasDerivAt_unlabeledBenefit_indep`,
  `Papers.«arxiv-2510.07509».coTrainingBenefit_strictMono_unlabeled`,
  `Papers.«arxiv-2510.07509».coTrainingBenefit_strictAnti_disagreement`,
  `Papers.«arxiv-2510.07509».unlabeledBenefit_strictMono_indep`,
  `Papers.«arxiv-2510.07509».coTrainingBenefit_strictMono_indep`: Proposition 3.6
  (`\label{prop:gamma}`) nonnegativity, exact partial derivatives, and strict monotonicity in the
  unlabeled fraction, inter-view agreement, and conditional independence strength.
- `Papers.«arxiv-2510.07509».generalizationBoundRHS`: right-hand side of the Theorem 3.7
  (`\label{theo2}`) PAC generalization bound.

## Source correspondence

- `templateArxiv.tex`, Section 3.3 (`\label{prop:gamma}`,
  `\label{theo2}`, `\label{cor:NU}`, `\label{cor:views}`, lines 291–422).

## Source notes

None for the definitions and Proposition 3.6 statements in this module; see
`Papers/arxiv-2510.07509/Generalization.lean` and `Papers/arxiv-2510.07509/Errata.lean` for
discrepancies in Theorem 3.7.
-/

@[expose] public section

namespace Papers.arxiv_2510_07509

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### 1. Unlabeled Benefit $\Gamma$ and Proposition 3.6 -/

section BenefitTerm

/-- Unlabeled sample fraction $\eta = \frac{N_U}{N_L + N_U}$. -/
noncomputable def unlabeledFraction (N_L N_U : ℕ) : ℝ :=
  (N_U : ℝ) / ((N_L : ℝ) + (N_U : ℝ))

/-- Definitional expansion of `unlabeledFraction`. -/
lemma unlabeledFraction_def (N_L N_U : ℕ) :
    unlabeledFraction N_L N_U = (N_U : ℝ) / ((N_L : ℝ) + (N_U : ℝ)) := rfl

/-- Nonnegativity of `unlabeledFraction`. -/
theorem unlabeledFraction_nonneg (N_L N_U : ℕ) : 0 ≤ unlabeledFraction N_L N_U := by
  rw [unlabeledFraction_def]
  positivity

/-- Unit upper bound `unlabeledFraction N_L N_U ≤ 1`. -/
theorem unlabeledFraction_le_one (N_L N_U : ℕ) : unlabeledFraction N_L N_U ≤ 1 := by
  rw [unlabeledFraction_def]
  rcases Nat.eq_zero_or_pos (N_L + N_U) with h0 | hpos
  · have hL : N_L = 0 := by omega
    have hU : N_U = 0 := by omega
    simp [hL, hU]
  · have hden : (0 : ℝ) < (N_L : ℝ) + (N_U : ℝ) := by exact_mod_cast hpos
    rw [div_le_one hden]
    linarith [show (0 : ℝ) ≤ (N_L : ℝ) from Nat.cast_nonneg N_L]

/-- Positivity of `unlabeledFraction N_L N_U` when $0 < N_U$. -/
theorem unlabeledFraction_pos {N_L N_U : ℕ} (hU : 0 < N_U) :
    0 < unlabeledFraction N_L N_U := by
  rw [unlabeledFraction_def]
  positivity

/-- Strict upper bound `unlabeledFraction N_L N_U < 1` when $0 < N_L$. -/
theorem unlabeledFraction_lt_one {N_L N_U : ℕ} (hL : 0 < N_L) :
    unlabeledFraction N_L N_U < 1 := by
  rw [unlabeledFraction_def]
  have hden : (0 : ℝ) < (N_L : ℝ) + (N_U : ℝ) := by positivity
  rw [div_lt_one hden]
  linarith [show (0 : ℝ) < (N_L : ℝ) from Nat.cast_pos.mpr hL]

/-- Strict monotonicity of `unlabeledFraction N_L N_U` in $N_U$ for fixed $N_L > 0$. -/
theorem unlabeledFraction_strictMono {N_L N_U₁ N_U₂ : ℕ} (hL : 0 < N_L) (hU : N_U₁ < N_U₂) :
    unlabeledFraction N_L N_U₁ < unlabeledFraction N_L N_U₂ := by
  rw [unlabeledFraction_def, unlabeledFraction_def]
  have hd1 : (0 : ℝ) < (N_L : ℝ) + (N_U₁ : ℝ) := by positivity
  have hd2 : (0 : ℝ) < (N_L : ℝ) + (N_U₂ : ℝ) := by positivity
  rw [div_lt_div_iff₀ hd1 hd2]
  have hL_pos : (0 : ℝ) < (N_L : ℝ) := Nat.cast_pos.mpr hL
  have hU_lt : (N_U₁ : ℝ) < (N_U₂ : ℝ) := Nat.cast_lt.mpr hU
  nlinarith

/-- Co-training unlabeled benefit function
$\Gamma(\eta, d, \mathrm{indep}) = c_\Gamma \cdot \eta \cdot (1 - d) \cdot \mathrm{indep}$
with scaling constant $c_\Gamma > 0$ (matching Figure `\ref{fig:gamma-sim}`, line 419). -/
def unlabeledBenefit (cΓ η d indep : ℝ) : ℝ :=
  cΓ * η * (1 - d) * indep

/-- Definitional expansion of `unlabeledBenefit`. -/
lemma unlabeledBenefit_def (cΓ η d indep : ℝ) :
    unlabeledBenefit cΓ η d indep = cΓ * η * (1 - d) * indep := rfl

/-- Evaluated co-training unlabeled benefit $\Gamma(N_U/(N_L+N_U), d(h^{(1)}, h^{(2)}),
\mathrm{indep}(P))$ on a joint distribution $P$ and view classifiers $h^{(1)}, h^{(2)}$. -/
noncomputable def coTrainingBenefit {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (cΓ : ℝ) (N_L N_U : ℕ)
    (h₁ : X₁ → Bool) (h₂ : X₂ → Bool) : ℝ :=
  unlabeledBenefit cΓ (unlabeledFraction N_L N_U) (disagreementRate P h₁ h₂)
    (condIndepStrength P)

/-- Definitional expansion of `coTrainingBenefit`. -/
lemma coTrainingBenefit_def {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (cΓ : ℝ) (N_L N_U : ℕ)
    (h₁ : X₁ → Bool) (h₂ : X₂ → Bool) :
    coTrainingBenefit P cΓ N_L N_U h₁ h₂ =
      unlabeledBenefit cΓ (unlabeledFraction N_L N_U) (disagreementRate P h₁ h₂)
        (condIndepStrength P) := rfl

/-- **Proposition 3.6 (`\label{prop:gamma}`), nonnegativity**: $\Gamma(\eta, d, \mathrm{indep})
\ge 0$ whenever $c_\Gamma \ge 0$, $\eta \ge 0$, $d \le 1$, and $\mathrm{indep} \ge 0$. -/
theorem unlabeledBenefit_nonneg {cΓ η d indep : ℝ}
    (hc : 0 ≤ cΓ) (hη : 0 ≤ η) (hd : d ≤ 1) (hi : 0 ≤ indep) :
    0 ≤ unlabeledBenefit cΓ η d indep := by
  rw [unlabeledBenefit_def]
  have h1d : 0 ≤ 1 - d := sub_nonneg.mpr hd
  positivity

/-- **Proposition 3.6 (`\label{prop:gamma}`), nonnegativity on any probability distribution**:
`0 ≤ coTrainingBenefit P cΓ N_L N_U h₁ h₂` whenever $0 \le c_\Gamma$. -/
theorem coTrainingBenefit_nonneg {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) [IsProbabilityMeasure P]
    {cΓ : ℝ} (hc : 0 ≤ cΓ) (N_L N_U : ℕ) (h₁ : X₁ → Bool) (h₂ : X₂ → Bool) :
    0 ≤ coTrainingBenefit P cΓ N_L N_U h₁ h₂ :=
  unlabeledBenefit_nonneg hc (unlabeledFraction_nonneg N_L N_U)
    (disagreementRate_le_one P h₁ h₂) (condIndepStrength_nonneg P)

/-- **Proposition 3.6 (`\label{prop:gamma}`), partial derivative in $\eta$**:
$\frac{\partial \Gamma}{\partial \eta} = c_\Gamma (1 - d)\,\mathrm{indep} > 0$ when
$c_\Gamma > 0$, $d < 1$, and $\mathrm{indep} > 0$. -/
theorem hasDerivAt_unlabeledBenefit_frac (cΓ η d indep : ℝ) :
    HasDerivAt (fun x ↦ unlabeledBenefit cΓ x d indep) (cΓ * (1 - d) * indep) η := by
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 η := hasDerivAt_id η
  have h1 : HasDerivAt (fun x : ℝ ↦ cΓ * x) (cΓ * 1) η := hid.const_mul cΓ
  have h2 : HasDerivAt (fun x : ℝ ↦ cΓ * x * (1 - d)) (cΓ * 1 * (1 - d)) η :=
    h1.mul_const (1 - d)
  have h3 : HasDerivAt (fun x : ℝ ↦ cΓ * x * (1 - d) * indep) (cΓ * 1 * (1 - d) * indep) η :=
    h2.mul_const indep
  simpa [unlabeledBenefit_def] using h3

/-- Positivity of the partial derivative $\frac{\partial \Gamma}{\partial \eta}$ under
$c_\Gamma > 0$, $d < 1$, and $\mathrm{indep} > 0$. -/
theorem partial_unlabeledBenefit_frac_pos {cΓ d indep : ℝ}
    (hc : 0 < cΓ) (hd : d < 1) (hi : 0 < indep) :
    0 < cΓ * (1 - d) * indep := by
  have h1d : 0 < 1 - d := sub_pos.mpr hd
  positivity

/-- **Proposition 3.6 (`\label{prop:gamma}`), partial derivative in disagreement $d$**:
$\frac{\partial \Gamma}{\partial d} = - c_\Gamma \eta\,\mathrm{indep} < 0$ when
$c_\Gamma > 0$, $\eta > 0$, and $\mathrm{indep} > 0$. -/
theorem hasDerivAt_unlabeledBenefit_disagreement (cΓ η d indep : ℝ) :
    HasDerivAt (fun x ↦ unlabeledBenefit cΓ η x indep) (-(cΓ * η * indep)) d := by
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) d := by
    have h0 := (hasDerivAt_const d (1 : ℝ)).sub (hasDerivAt_id d)
    have h1 : (0 : ℝ) - 1 = -1 := by norm_num
    rwa [h1] at h0
  have h1 : HasDerivAt (fun x : ℝ ↦ cΓ * η * (1 - x)) (cΓ * η * (-1)) d :=
    hsub.const_mul (cΓ * η)
  have h2 : HasDerivAt (fun x : ℝ ↦ cΓ * η * (1 - x) * indep) (cΓ * η * (-1) * indep) d :=
    h1.mul_const indep
  simpa [unlabeledBenefit_def, mul_comm, mul_left_comm, mul_assoc] using h2

/-- Negativity of the partial derivative $\frac{\partial \Gamma}{\partial d}$ under
$c_\Gamma > 0$, $\eta > 0$, and $\mathrm{indep} > 0$. -/
theorem partial_unlabeledBenefit_disagreement_neg {cΓ η indep : ℝ}
    (hc : 0 < cΓ) (hη : 0 < η) (hi : 0 < indep) :
    -(cΓ * η * indep) < 0 := by
  have hpos : 0 < cΓ * η * indep := by positivity
  linarith

/-- **Proposition 3.6 (`\label{prop:gamma}`), partial derivative in independence strength**:
$\frac{\partial \Gamma}{\partial\,\mathrm{indep}} = c_\Gamma \eta (1 - d) > 0$ when
$c_\Gamma > 0$, $\eta > 0$, and $d < 1$. -/
theorem hasDerivAt_unlabeledBenefit_indep (cΓ η d indep : ℝ) :
    HasDerivAt (fun x ↦ unlabeledBenefit cΓ η d x) (cΓ * η * (1 - d)) indep := by
  simpa [unlabeledBenefit_def] using (hasDerivAt_id indep).const_mul (cΓ * η * (1 - d))

/-- Positivity of the partial derivative $\frac{\partial \Gamma}{\partial\,\mathrm{indep}}$ under
$c_\Gamma > 0$, $\eta > 0$, and $d < 1$. -/
theorem partial_unlabeledBenefit_indep_pos {cΓ η d : ℝ}
    (hc : 0 < cΓ) (hη : 0 < η) (hd : d < 1) :
    0 < cΓ * η * (1 - d) := by
  have h1d : 0 < 1 - d := sub_pos.mpr hd
  positivity

/-- **Proposition 3.6 (`\label{prop:gamma}`), (i)**: $\Gamma$ strictly increases with the unlabeled
sample count $N_U$ (equivalently with $\eta = N_U / (N_L + N_U)$) for fixed $N_L > 0$,
$d(h^{(1)}, h^{(2)}) < 1$, and $\mathrm{indep}(P) > 0$. -/
theorem coTrainingBenefit_strictMono_unlabeled {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] (P : Measure (X₁ × X₂ × Bool))
    {cΓ : ℝ} (hc : 0 < cΓ) {N_L N_U₁ N_U₂ : ℕ} (hL : 0 < N_L) (hU : N_U₁ < N_U₂)
    {h₁ : X₁ → Bool} {h₂ : X₂ → Bool}
    (hd : disagreementRate P h₁ h₂ < 1) (hi : 0 < condIndepStrength P) :
    coTrainingBenefit P cΓ N_L N_U₁ h₁ h₂ < coTrainingBenefit P cΓ N_L N_U₂ h₁ h₂ := by
  rw [coTrainingBenefit_def, coTrainingBenefit_def, unlabeledBenefit_def, unlabeledBenefit_def]
  have hfrac := unlabeledFraction_strictMono hL hU
  have hfactor : 0 < cΓ * (1 - disagreementRate P h₁ h₂) * condIndepStrength P :=
    partial_unlabeledBenefit_frac_pos hc hd hi
  nlinarith

/-- **Proposition 3.6 (`\label{prop:gamma}`), (ii)**: $\Gamma$ strictly increases as the inter-view
disagreement rate $d(h^{(1)}, h^{(2)})$ strictly decreases. -/
theorem coTrainingBenefit_strictAnti_disagreement {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] (P : Measure (X₁ × X₂ × Bool))
    {cΓ : ℝ} (hc : 0 < cΓ) {N_L N_U : ℕ} (hU : 0 < N_U)
    {h₁ h₁' : X₁ → Bool} {h₂ h₂' : X₂ → Bool}
    (hd : disagreementRate P h₁ h₂ < disagreementRate P h₁' h₂')
    (hi : 0 < condIndepStrength P) :
    coTrainingBenefit P cΓ N_L N_U h₁' h₂' < coTrainingBenefit P cΓ N_L N_U h₁ h₂ := by
  rw [coTrainingBenefit_def, coTrainingBenefit_def, unlabeledBenefit_def, unlabeledBenefit_def]
  have hη : 0 < unlabeledFraction N_L N_U := unlabeledFraction_pos hU
  have hfactor : 0 < cΓ * unlabeledFraction N_L N_U * condIndepStrength P := by positivity
  nlinarith

/-- **Proposition 3.6 (`\label{prop:gamma}`), (iii)**: $\Gamma$ strictly increases with stronger
conditional independence $\mathrm{indep}_1 < \mathrm{indep}_2$ at fixed unlabeled fraction
$\eta > 0$ and disagreement $d < 1$. -/
theorem unlabeledBenefit_strictMono_indep {cΓ η d indep₁ indep₂ : ℝ}
    (hc : 0 < cΓ) (hη : 0 < η) (hd : d < 1) (hi : indep₁ < indep₂) :
    unlabeledBenefit cΓ η d indep₁ < unlabeledBenefit cΓ η d indep₂ := by
  rw [unlabeledBenefit_def, unlabeledBenefit_def]
  have hfactor : 0 < cΓ * η * (1 - d) := partial_unlabeledBenefit_indep_pos hc hη hd
  nlinarith

/-- **Proposition 3.6 (`\label{prop:gamma}`), (iii) on `coTrainingBenefit`**: $\Gamma$ strictly
increases with stronger conditional independence $\mathrm{indep}(P_1) < \mathrm{indep}(P_2)$
at fixed sample sizes $N_L, N_U$ with $N_U > 0$ and matched disagreement rate
$d_{P_1}(h^{(1)}, h^{(2)}) = d_{P_2}(h'^{(1)}, h'^{(2)}) < 1$. -/
theorem coTrainingBenefit_strictMono_indep {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P₁ P₂ : Measure (X₁ × X₂ × Bool))
    {cΓ : ℝ} (hc : 0 < cΓ) {N_L N_U : ℕ} (hU : 0 < N_U)
    {h₁ : X₁ → Bool} {h₂ : X₂ → Bool} {h₁' : X₁ → Bool} {h₂' : X₂ → Bool}
    (hd_eq : disagreementRate P₁ h₁ h₂ = disagreementRate P₂ h₁' h₂')
    (hd : disagreementRate P₁ h₁ h₂ < 1)
    (hi : condIndepStrength P₁ < condIndepStrength P₂) :
    coTrainingBenefit P₁ cΓ N_L N_U h₁ h₂ < coTrainingBenefit P₂ cΓ N_L N_U h₁' h₂' := by
  rw [coTrainingBenefit_def, coTrainingBenefit_def, hd_eq]
  exact unlabeledBenefit_strictMono_indep hc (unlabeledFraction_pos hU) (hd_eq ▸ hd) hi

end BenefitTerm

/-! ### 2. Generalization Bound Right-Hand Side -/

section BoundRHS

/-- Right-hand side of the Theorem 3.7 (`\label{theo2}`) PAC generalization bound:
$\hat{R}_{N_L} + C_1 \sqrt{(d_{\mathrm{eff}} \ln(N_L / d_{\mathrm{eff}}) + \ln(1/\delta)) / N_L}
- \Gamma(N_U / (N_L + N_U), d_{\mathrm{agree}}, \mathrm{indep})
+ C_2 \sqrt{\ln(1/\delta) / (N_L + N_U)}$. -/
noncomputable def generalizationBoundRHS (empRisk C₁ : ℝ) (d_eff N_L N_U : ℕ)
    (cΓ dAgree indep C₂ δ : ℝ) : ℝ :=
  empRisk +
    C₁ * √(((d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) + Real.log (1 / δ)) / (N_L : ℝ)) -
    unlabeledBenefit cΓ (unlabeledFraction N_L N_U) dAgree indep +
    C₂ * √(Real.log (1 / δ) / ((N_L : ℝ) + (N_U : ℝ)))

/-- Definitional expansion of `generalizationBoundRHS`. -/
lemma generalizationBoundRHS_def (empRisk C₁ : ℝ) (d_eff N_L N_U : ℕ)
    (cΓ dAgree indep C₂ δ : ℝ) :
    generalizationBoundRHS empRisk C₁ d_eff N_L N_U cΓ dAgree indep C₂ δ =
      empRisk +
        C₁ * √(((d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) + Real.log (1 / δ)) /
          (N_L : ℝ)) -
        unlabeledBenefit cΓ (unlabeledFraction N_L N_U) dAgree indep +
        C₂ * √(Real.log (1 / δ) / ((N_L : ℝ) + (N_U : ℝ))) := rfl

end BoundRHS

end Papers.arxiv_2510_07509
