module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganesh Vishnu Avhad, Ananya Lahiri,
   Sudheesh K. Kattumannil, "On testing the class of symmetry using entropy characterization and
   empirical likelihood approach", arXiv:2505.08565, https://arxiv.org/abs/2505.08565. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2505.08565/README.md.
-/

public import Papers.arxiv_2505_08565.Defs
public import Papers.arxiv_2505_08565.UStatAndOrderStat
public import TauCeti.Probability.Distributions.SkewNormal.Basic

import PaperLib.Statistics.Asymptotic.JackknifeUStatistic

/-!
# Skewed Alternative Families and Finite-Sample Evaluations

Formalization of the skewed alternative distribution families from Section 4 (lines 615–627) and
the airborne communication transceiver repair-time dataset (`Table \ref{dataset1}`, Section 5,
lines 810–813, and Table 5, `\label{tab: results}`, line 836) together with exact finite-sample
evaluations of $\widehat{\Delta}_n$, jackknife empirical likelihood, and adjusted jackknife
empirical likelihood from Avhad, Lahiri, and Kattumannil (`arXiv:2505.08565`), proved under
standard Lean axioms.

## Main declarations

- `fernandezSteelPDF_zero`, `fernandezSteelPDF_nonneg`, `fernandezSteelPDF_asymm`:
  null-symmetry reduction at $\theta = 0$, nonnegativity, and asymmetry for $\theta > 0$ of the
  Fernández–Steel skewed density family.
- `azzaliniPDF_zero`, `azzaliniPDF_nonneg`, `azzaliniPDF_add_neg`, `azzaliniPDF_asymm`,
  `azzaliniPDF_eq_skewNormalPDFReal`: null-symmetry reduction at $\theta = 0$, nonnegativity,
  reflection-sum identity $g(x; \theta) + g(-x; \theta) = 2 f(x)$, asymmetry, and
  identification with `TauCeti.Probability.skewNormalPDFReal 0 1` for the standard normal
  baseline.
- `contaminationCDF_zero_theta`, `contaminationCDF_monotone`, `contaminationCDF_asymm`,
  `contaminationCDF_half_symm`, `contaminationCDF_asymm_center_half`: null-symmetry reduction at
  $\theta = 0$, monotonicity for $\theta \in [0, 1]$, asymmetry about $0$ at $\pm \beta / 2$,
  and symmetry/asymmetry about $\beta / 2$ for $\theta = 1 / 2$ vs. $\theta \ne 1 / 2$.
- `transceiverRepairData`, `transceiverRepairData_monotone`, `transceiverRepairData_pos`,
  `symmetryUStat_transceiverRepairData`, `symmetryUStat_transceiverRepairData_ne_table5`:
  the 45 active repair times (in hours) from Table 4 (`Table \ref{dataset1}`), verified
  sorted, strictly positive, and yielding $\widehat{\Delta}_{45} = 79699 / 141900 \ne 0.4494$
  (Table 5).
- `symmetryUStat_symmetric_sample`, `symmetryUStat_skewed_sample`:
  exact finite-sample evaluations on non-degenerate 4-point samples showing
  $\widehat{\Delta}_4 = 0$ and $-2 \log \mathcal{R} = 0$ on $(0, 1, 2, 3)$ and
  $\widehat{\Delta}_4 = 1 / 2 > 0$ on $(0, 0, 0, 4)$.

## Source correspondence

- `fernandezSteelPDF_zero`, `fernandezSteelPDF_nonneg`, `fernandezSteelPDF_asymm`:
  Section 4, first bullet (line 617).
- `azzaliniPDF_zero`, `azzaliniPDF_nonneg`, `azzaliniPDF_add_neg`, `azzaliniPDF_asymm`,
  `azzaliniPDF_eq_skewNormalPDFReal`: Section 4, second bullet (line 622).
- `contaminationCDF_zero_theta`, `contaminationCDF_monotone`, `contaminationCDF_asymm`,
  `contaminationCDF_half_symm`, `contaminationCDF_asymm_center_half`: Section 4, third bullet
  (line 626).
- `transceiverRepairData`, `transceiverRepairData_monotone`, `transceiverRepairData_pos`,
  `symmetryUStat_transceiverRepairData`, `symmetryUStat_transceiverRepairData_ne_table5`:
  Section 5, Example 2, Table 4 (`\label{dataset1}`, lines 810–813) and Table 5
  (`\label{tab: results}`, line 836).
- `symmetryUStat_symmetric_sample`, `symmetryUStat_skewed_sample`:
  Section 3 (`\label{test statistic}`, line 330) and Section 3.1 (`\label{R}`, line 476).

## Formalization notes

- In Section 5, Table 5 (`\label{tab: results}`, line 836), the printed SCR test statistic for
  Example 2 is $0.4494$, whereas exact evaluation on Table 4 (`\label{dataset1}`) yields
  $\widehat{\Delta}_{45} = 79699 / 141900 \ne 4494 / 10000$
  (`symmetryUStat_transceiverRepairData_ne_table5`).
-/

public section

namespace Papers.arxiv_2505_08565

open MeasureTheory ProbabilityTheory

/-! ### 1. Skewed Alternative Families (Section 4, lines 615–627) -/

/-- At $\theta = 0$, the Fernández–Steel skewed density reduces to the baseline density $f$. -/
theorem fernandezSteelPDF_zero (f : ℝ → ℝ) (x : ℝ) :
    fernandezSteelPDF f 0 x = f x := by
  rw [fernandezSteelPDF_def]
  simp

/-- Nonnegativity of the baseline function $f$ implies nonnegativity of `fernandezSteelPDF f θ`.
-/
theorem fernandezSteelPDF_nonneg {f : ℝ → ℝ} (hf : ∀ y : ℝ, 0 ≤ f y) (θ x : ℝ) :
    0 ≤ fernandezSteelPDF f θ x := by
  rw [fernandezSteelPDF_def]
  split_ifs <;> exact hf _

/-- For an even baseline function $f$ that is strictly antitone on $[0, \infty)$ and any
skewness parameter $\theta > 0$, `fernandezSteelPDF f θ (-x) ≠ fernandezSteelPDF f θ x` for all
$x > 0$. -/
theorem fernandezSteelPDF_asymm {f : ℝ → ℝ} {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x)
    (heven : ∀ y : ℝ, f (-y) = f y) (hanti : StrictAntiOn f (Set.Ici 0)) :
    fernandezSteelPDF f θ (-x) ≠ fernandezSteelPDF f θ x := by
  have hneg : -x < 0 := neg_lt_zero.mpr hx
  have hnotneg : ¬(x < 0) := not_lt.mpr hx.le
  rw [fernandezSteelPDF_def, fernandezSteelPDF_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd hneg h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnotneg)]
  have h1θ_pos : 0 < 1 + θ := by linarith
  have h1θ_gt : 1 < 1 + θ := by linarith
  have harg_eq : -x / (1 + θ) = -(x / (1 + θ)) := neg_div (1 + θ) x
  rw [harg_eq, heven]
  have hu_mem : x / (1 + θ) ∈ Set.Ici (0 : ℝ) := div_nonneg hx.le h1θ_pos.le
  have hv_mem : (1 + θ) * x ∈ Set.Ici (0 : ℝ) := mul_nonneg h1θ_pos.le hx.le
  have hlt : x / (1 + θ) < (1 + θ) * x := by
    calc
      x / (1 + θ) < x := (div_lt_iff₀ h1θ_pos).mpr (by nlinarith)
      _ < (1 + θ) * x := by nlinarith
  exact ne_of_gt (hanti hu_mem hv_mem hlt)

/-- At $\theta = 0$, if $F(0) = 1 / 2$, the Azzalini skew-symmetric density reduces to $f$. -/
theorem azzaliniPDF_zero (f : ℝ → ℝ) {F : ℝ → ℝ} (hF0 : F 0 = 1 / 2) (x : ℝ) :
    azzaliniPDF f F 0 x = f x := by
  rw [azzaliniPDF_def, zero_mul, hF0]
  ring

/-- Nonnegativity of `azzaliniPDF f F θ x` whenever $f(x) \ge 0$ and $F(\theta x) \ge 0$. -/
theorem azzaliniPDF_nonneg {f F : ℝ → ℝ} {θ x : ℝ} (hf : 0 ≤ f x) (hF : 0 ≤ F (θ * x)) :
    0 ≤ azzaliniPDF f F θ x := by
  rw [azzaliniPDF_def]
  positivity

/-- Reflection-sum identity $g(x; \theta) + g(-x; \theta) = 2 f(x)$ for an even baseline $f$
and symmetric CDF $F$ satisfying $F(-y) + F(y) = 1$. -/
theorem azzaliniPDF_add_neg {f F : ℝ → ℝ} {θ x : ℝ}
    (hf : f (-x) = f x) (hF : ∀ y : ℝ, F (-y) + F y = 1) :
    azzaliniPDF f F θ x + azzaliniPDF f F θ (-x) = 2 * f x := by
  rw [azzaliniPDF_def, azzaliniPDF_def, hf, mul_neg]
  have h1 : F (-(θ * x)) + F (θ * x) = 1 := hF (θ * x)
  calc
    2 * f x * F (θ * x) + 2 * f x * F (-(θ * x))
        = 2 * f x * (F (-(θ * x)) + F (θ * x)) := by ring
    _ = 2 * f x * 1 := by rw [h1]
    _ = 2 * f x := mul_one _

/-- Asymmetry of the Azzalini skew-symmetric density: for $\theta \ne 0$ and $x \ne 0$ with
$f(x) > 0$, $f(-x) = f(x)$, $F(-y) + F(y) = 1$, and $F(\theta x) \ne 1 / 2$, we have
$g(-x; \theta) \ne g(x; \theta)$. -/
theorem azzaliniPDF_asymm {f F : ℝ → ℝ} {θ x : ℝ} (hθ : θ ≠ 0) (hx : x ≠ 0)
    (hf_pos : 0 < f x) (hf_even : f (-x) = f x) (hF_sym : ∀ y : ℝ, F (-y) + F y = 1)
    (hF_ne : F (θ * x) ≠ 1 / 2) :
    azzaliniPDF f F θ (-x) ≠ azzaliniPDF f F θ x := by
  have hθx : θ * x ≠ 0 := mul_ne_zero hθ hx
  intro heq
  rw [azzaliniPDF_def, azzaliniPDF_def, hf_even, mul_neg] at heq
  have h2f_ne : 2 * f x ≠ 0 := by linarith
  have hFeq : F (-(θ * x)) = F (θ * x) := mul_left_cancel₀ h2f_ne heq
  have hF1 : F (-(θ * x)) + F (θ * x) = 1 := hF_sym (θ * x)
  exact hF_ne (by linarith)

/-- With standard normal baseline density and CDF, `azzaliniPDF` coincides with the standard
skew-normal density `TauCeti.Probability.skewNormalPDFReal 0 1`. -/
theorem azzaliniPDF_eq_skewNormalPDFReal (θ x : ℝ) :
    azzaliniPDF (gaussianPDFReal 0 1) (cdf (gaussianReal 0 1)) θ x =
      TauCeti.Probability.skewNormalPDFReal 0 1 θ x := by
  rw [azzaliniPDF_def, TauCeti.Probability.skewNormalPDFReal_of_pos zero_lt_one]
  simp only [sub_zero, div_one]

/-- At $\theta = 0$, the location-contamination CDF reduces to the baseline CDF $F$. -/
theorem contaminationCDF_zero_theta (F : ℝ → ℝ) (β x : ℝ) :
    contaminationCDF F 0 β x = F x := by
  rw [contaminationCDF_def]
  ring

/-- For $\theta \in [0, 1]$ and monotone $F$, the location-contamination CDF
$x \mapsto G(x; \theta, \beta)$ is monotone. -/
theorem contaminationCDF_monotone {F : ℝ → ℝ} {θ β : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hF : Monotone F) :
    Monotone (contaminationCDF F θ β) := by
  intro x y hxy
  rw [contaminationCDF_def, contaminationCDF_def]
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  exact add_le_add (mul_le_mul_of_nonneg_left (hF hxy) h1)
    (mul_le_mul_of_nonneg_left (hF (sub_le_sub_right hxy β)) hθ0)

/-- For $\theta \in (0, 1)$, $\beta > 0$, strictly monotone $F$, and symmetric $F$
($\forall y,\, F(-y) + F(y) = 1$), the location-contamination CDF violates symmetry about $0$ at
$\pm \beta / 2$: $G(-\beta / 2; \theta, \beta) + G(\beta / 2; \theta, \beta) \ne 1$. -/
theorem contaminationCDF_asymm {F : ℝ → ℝ} {θ β : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hβ : 0 < β) (hF_mono : StrictMono F)
    (hF_sym : ∀ y : ℝ, F (-y) + F y = 1) :
    contaminationCDF F θ β (-β / 2) + contaminationCDF F θ β (β / 2) ≠ 1 := by
  rw [contaminationCDF_def, contaminationCDF_def]
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hsym_half : F (-β / 2) + F (β / 2) = 1 := by
    simpa [neg_div] using hF_sym (β / 2)
  have hlt_arg : -β / 2 - β < β / 2 := by linarith
  have hF_lt : F (-β / 2 - β) < F (β / 2) := hF_mono hlt_arg
  have hsub_eq : β / 2 - β = -β / 2 := by ring
  rw [hsub_eq]
  have hsum_lt :
      (1 - θ) * F (-β / 2) + θ * F (-β / 2 - β) +
        ((1 - θ) * F (β / 2) + θ * F (-β / 2)) < 1 := by
    calc
      (1 - θ) * F (-β / 2) + θ * F (-β / 2 - β) +
          ((1 - θ) * F (β / 2) + θ * F (-β / 2))
          = (1 - θ) * (F (-β / 2) + F (β / 2)) +
              θ * (F (-β / 2 - β) + F (-β / 2)) := by ring
      _ = (1 - θ) * 1 + θ * (F (-β / 2 - β) + F (-β / 2)) := by rw [hsym_half]
      _ < (1 - θ) * 1 + θ * (F (β / 2) + F (-β / 2)) := by
            gcongr
      _ = (1 - θ) * 1 + θ * 1 := by
            rw [add_comm (F (β / 2)) (F (-β / 2)), hsym_half]
      _ = 1 := by ring
  exact ne_of_lt hsum_lt

/-- For $\theta = 1 / 2$ and symmetric $F$ ($\forall y,\, F(-y) + F(y) = 1$), the
location-contamination CDF is symmetric about $\beta / 2$:
$G(\beta / 2 - x; 1 / 2, \beta) + G(\beta / 2 + x; 1 / 2, \beta) = 1$. -/
theorem contaminationCDF_half_symm {F : ℝ → ℝ} (hF_sym : ∀ y : ℝ, F (-y) + F y = 1)
    (β x : ℝ) :
    contaminationCDF F (1 / 2) β (β / 2 - x) + contaminationCDF F (1 / 2) β (β / 2 + x) = 1 := by
  rw [contaminationCDF_def, contaminationCDF_def]
  have hsub1 : β / 2 - x - β = -(β / 2 + x) := by ring
  have hsub2 : β / 2 + x - β = -(β / 2 - x) := by ring
  rw [hsub1, hsub2]
  have h1 : F (-(β / 2 + x)) + F (β / 2 + x) = 1 := hF_sym (β / 2 + x)
  have h2 : F (-(β / 2 - x)) + F (β / 2 - x) = 1 := hF_sym (β / 2 - x)
  calc
    (1 - (1 / 2 : ℝ)) * F (β / 2 - x) + (1 / 2 : ℝ) * F (-(β / 2 + x)) +
        ((1 - (1 / 2 : ℝ)) * F (β / 2 + x) + (1 / 2 : ℝ) * F (-(β / 2 - x)))
        = (1 / 2 : ℝ) * (F (-(β / 2 - x)) + F (β / 2 - x)) +
            (1 / 2 : ℝ) * (F (-(β / 2 + x)) + F (β / 2 + x)) := by ring
    _ = (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 := by rw [h2, h1]
    _ = 1 := by norm_num

/-- For $\theta \ne 1 / 2$, $\beta > 0$, strictly monotone $F$, and symmetric $F$
($\forall y,\, F(-y) + F(y) = 1$), the location-contamination CDF is not symmetric about
$\beta / 2$: $G(0; \theta, \beta) + G(\beta; \theta, \beta) \ne 1$. -/
theorem contaminationCDF_asymm_center_half {F : ℝ → ℝ} {θ β : ℝ}
    (hθ : θ ≠ 1 / 2) (hβ : 0 < β) (hF_mono : StrictMono F)
    (hF_sym : ∀ y : ℝ, F (-y) + F y = 1) :
    contaminationCDF F θ β 0 + contaminationCDF F θ β β ≠ 1 := by
  have hF0 : F 0 = 1 / 2 := by
    have h0 := hF_sym 0
    rw [neg_zero] at h0
    linarith
  have hFneg : F (-β) = 1 - F β := by linarith [hF_sym β]
  have hdiff :
      contaminationCDF F θ β 0 + contaminationCDF F θ β β - 1 =
        (1 - 2 * θ) * (F β - 1 / 2) := by
    rw [contaminationCDF_def, contaminationCDF_def, zero_sub, sub_self, hF0, hFneg]
    ring
  have h1θ : 1 - 2 * θ ≠ 0 := fun h ↦ hθ (by linarith)
  have hFβ : F β - 1 / 2 ≠ 0 := ne_of_gt (by linarith [hF_mono hβ])
  have hprod : (1 - 2 * θ) * (F β - 1 / 2) ≠ 0 := mul_ne_zero h1θ hFβ
  intro heq
  apply hprod
  linarith

/-! ### 2. Airborne Communication Transceiver Repair-Time Dataset (`Table \ref{dataset1}`) -/

/-- The 45 active repair times (in hours) for an airborne communication transceiver reported in
Example 2, Table 4 (`\label{dataset1}`, lines 810–813). -/
def transceiverRepairData : Fin 45 → ℝ :=
  ![0.2, 0.3, 0.5, 0.5, 0.5, 0.5, 0.6, 0.6, 0.7, 0.7, 0.7, 0.8,
    0.8, 1.0, 1.0, 1.0, 1.0, 1.1, 1.3, 1.5, 1.5, 1.5, 1.5, 2.0,
    2.0, 2.2, 2.5, 3.0, 3.0, 3.3, 3.3, 4.0, 4.0, 4.5, 4.7, 5.0,
    5.4, 5.4, 7.0, 7.5, 8.8, 9.0, 10.3, 22.0, 24.5]

/-- Defining equation for `transceiverRepairData`. -/
theorem transceiverRepairData_def :
    transceiverRepairData =
      ![0.2, 0.3, 0.5, 0.5, 0.5, 0.5, 0.6, 0.6, 0.7, 0.7, 0.7, 0.8,
        0.8, 1.0, 1.0, 1.0, 1.0, 1.1, 1.3, 1.5, 1.5, 1.5, 1.5, 2.0,
        2.0, 2.2, 2.5, 3.0, 3.0, 3.3, 3.3, 4.0, 4.0, 4.5, 4.7, 5.0,
        5.4, 5.4, 7.0, 7.5, 8.8, 9.0, 10.3, 22.0, 24.5] := by
  rw [transceiverRepairData]

private lemma transceiverRepairData_step_le (k : ℕ) (hk : k + 1 < 45) :
    transceiverRepairData ⟨k, by omega⟩ ≤ transceiverRepairData ⟨k + 1, hk⟩ := by
  have hk' : k < 44 := by omega
  interval_cases k <;> norm_num [transceiverRepairData_def]

/-- The 45 observations in `transceiverRepairData` are ordered nondecreasingly. -/
theorem transceiverRepairData_monotone : Monotone transceiverRepairData := by
  intro i j hij
  rcases i with ⟨a, ha⟩
  rcases j with ⟨b, hb⟩
  change a ≤ b at hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    have had : a + d < 45 := by omega
    exact (ih had (Nat.le_add_right a d)).trans (transceiverRepairData_step_le (a + d) hb)

/-- Every active repair time in `transceiverRepairData` is strictly positive. -/
theorem transceiverRepairData_pos (i : Fin 45) : 0 < transceiverRepairData i := by
  fin_cases i <;> norm_num [transceiverRepairData_def]

/-- Exact $U$-statistic evaluation on the 45 repair times of `transceiverRepairData`
(`Table \ref{dataset1}`): $\widehat{\Delta}_{45} = 79699 / 141900 > 0$. -/
theorem symmetryUStat_transceiverRepairData :
    symmetryUStat transceiverRepairData = 79699 / 141900 ∧
      0 < symmetryUStat transceiverRepairData := by
  have hval : symmetryUStat transceiverRepairData = 79699 / 141900 := by
    rw [symmetryUStat_eq_orderStatFormula (by decide : 3 ≤ 45), symmetryOrderStatFormula_def]
    simp_rw [orderStatistic_eq_of_monotone transceiverRepairData_monotone]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      transceiverRepairData_def]
    norm_num
  exact ⟨hval, by linarith⟩

/-- The exact $U$-statistic evaluation `79699 / 141900` on `transceiverRepairData` differs from
the value `0.4494` printed in Table 5 (`\label{tab: results}`, line 836). -/
theorem symmetryUStat_transceiverRepairData_ne_table5 :
    symmetryUStat transceiverRepairData ≠ 4494 / 10000 := by
  rw [symmetryUStat_transceiverRepairData.1]
  norm_num

/-! ### 3. Finite-Sample Evaluations on Non-Degenerate 4-Point Samples -/

private lemma orderedUStatistic_fin3_eq_apply {h : (Fin 3 → ℝ) → ℝ}
    (hh : IsSymmetricKernel h) (y : Fin 3 → ℝ) :
    orderedUStatistic h y = h y := by
  have hne : Nonempty (Fin 3 ↪ Fin 3) := ⟨Function.Embedding.refl (Fin 3)⟩
  have hcard_ne : ((Fintype.card (Fin 3 ↪ Fin 3) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [orderedUStatistic_def, smul_eq_mul]
  have hterm : ∀ e : Fin 3 ↪ Fin 3, h (y ∘ e) = h y := fun e ↦ by
    let σ : Equiv.Perm (Fin 3) :=
      Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective, rfl⟩)
    exact hh σ y
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard_ne]

private lemma symmetryUStat_fin4_eq_avg_removeNth (x : Fin 4 → ℝ) :
    symmetryUStat x =
      (1 / 4 : ℝ) * (symmetryKernel ((0 : Fin 4).removeNth x) +
        symmetryKernel ((1 : Fin 4).removeNth x) +
        symmetryKernel ((2 : Fin 4).removeNth x) +
        symmetryKernel ((3 : Fin 4).removeNth x)) := by
  have hm := jackknifeMean_orderedUStatistic (by decide : 2 + 1 ≤ 3) symmetryKernel x
  rw [jackknifeMean_def, smul_eq_mul, ← symmetryUStat_apply] at hm
  simp_rw [jackknifeReplicate_apply,
    orderedUStatistic_fin3_eq_apply isSymmetricKernel_symmetryKernel] at hm
  rw [Fin.sum_univ_four] at hm
  push_cast at hm
  linarith

private lemma jelWilksStat_symmetryJackknifePseudoValue_eq_zero_of_symmetryUStat_eq_zero
    {n : ℕ} (hn : 2 + 1 ≤ n) {x : Fin (n + 1) → ℝ} (hx : symmetryUStat x = 0) :
    jelWilksStat (symmetryJackknifePseudoValue x) = 0 := by
  have hmean : empLikMean (symmetryJackknifePseudoValue x) = 0 := by
    rw [empLikMean_def, Fintype.card_fin]
    simp_rw [symmetryJackknifePseudoValue_apply, symmetryUStat_def]
    rw [avg_jackknifePseudoValue_orderedUStatistic hn symmetryKernel x, ← symmetryUStat_apply, hx]
  rw [jelWilksStat_def, empLikWilksStat_def, empLikLogRatio_def,
    empLikLambda_of_empLikMean_eq_zero hmean]
  simp

/-- Exact finite-sample evaluation on the symmetric 4-point sample $(0, 1, 2, 3)$:
$\widehat{\Delta}_4(0, 1, 2, 3) = 0$ and the jackknife empirical log-likelihood ratio statistic
$-2 \log \mathcal{R}$ vanishes identically. -/
theorem symmetryUStat_symmetric_sample :
    symmetryUStat (![0, 1, 2, 3] : Fin 4 → ℝ) = 0 ∧
      jelWilksStat (symmetryJackknifePseudoValue (![0, 1, 2, 3] : Fin 4 → ℝ)) = 0 := by
  have hstat : symmetryUStat (![0, 1, 2, 3] : Fin 4 → ℝ) = 0 := by
    rw [symmetryUStat_fin4_eq_avg_removeNth]
    simp only [symmetryKernel_apply, Fin.removeNth, Fin.succAbove]
    norm_num
  exact ⟨hstat,
    jelWilksStat_symmetryJackknifePseudoValue_eq_zero_of_symmetryUStat_eq_zero
      (by decide : 2 + 1 ≤ 3) hstat⟩

/-- Exact finite-sample evaluation on the right-skewed 4-point sample $(0, 0, 0, 4)$:
$\widehat{\Delta}_4(0, 0, 0, 4) = 1 / 2 > 0$. -/
theorem symmetryUStat_skewed_sample :
    symmetryUStat (![0, 0, 0, 4] : Fin 4 → ℝ) = 1 / 2 ∧
      0 < symmetryUStat (![0, 0, 0, 4] : Fin 4 → ℝ) := by
  have hstat : symmetryUStat (![0, 0, 0, 4] : Fin 4 → ℝ) = 1 / 2 := by
    rw [symmetryUStat_fin4_eq_avg_removeNth]
    simp only [symmetryKernel_apply, Fin.removeNth, Fin.succAbove]
    norm_num
  exact ⟨hstat, by linarith⟩

end Papers.arxiv_2505_08565
