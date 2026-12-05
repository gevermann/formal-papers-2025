module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Luo, Meng Zhang, Jin Xu, Junting
   Chen, Jianwei Huang, "Correlated-Sequence Differential Privacy", arXiv:2511.18025 (v1),
   https://arxiv.org/abs/2511.18025, DOI: https://doi.org/10.1109/ICCCN65249.2025.11133721.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.TotalVariationAmplification
public import Papers.arxiv_2511_18025.Preliminaries
public import Papers.arxiv_2511_18025.CSDP
public import Papers.arxiv_2511_18025.CSDPGeneralization
public import Papers.arxiv_2511_18025.KSensitivity
public import Papers.arxiv_2511_18025.CorrelationDegree
public import Papers.arxiv_2511_18025.TightBound

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Literal Theorem 2 (`thm:tight`) and Counterexamples

This module formalizes Definition 10 (`def:bdtv`, eqs. (705)–(716)) of Luo, Zhang, Xu, Chen, and
Huang, *Correlated-Sequence Differential Privacy* (`arXiv:2511.18025v1`), together with three
concrete counterexamples demonstrating why the literal tight-bound formula
$\epsilon_S^{\mathrm{tight}} = \bar{\Delta}(\Lambda, A_t)\,\epsilon_C$ in Theorem 2 (`thm:tight`,
eq. (729)) and Appendix C (`appendix:thm2`, `Yifan_CONF_v15.tex:1276, 1290`) fails without the
full Bayes-chain ratio $R_1 R_2 R_3$, the nonlinear $\ln(1 + \Delta(e^{\epsilon_C} - 1))$
amplification, and sensitivity/multi-coordinate scaling:

1. `theorem2_omitted_r3_counterexample`: on $s = 2$ binary users with 3-way parity coupling
   $Z_1 = X_1^{(0)} \oplus X_1^{(1)} \oplus Z_0$, we have $R_1 = R_2 = 1$ identically everywhere
   ($\bar{g} = \underline{g} = 1$) and $\Pr[z_i \mid x_i] = 1/2$ independent of $x_i$, so
   $\bar{\Delta}(\{\pi\}, A_1) = 0$; yet $R_3 \in \{0, 2\}$ couples $Z_1$ to $X_1^{(0)}$ and
   violates $(\bar{\Delta}\cdot\epsilon_C)$-CSDP for every $\varepsilon_C > 0$.
2. `theorem2_linear_vs_logexp_counterexample`: even for $s = 1$ (where $R_1 = R_2 = R_3 = 1$,
   $\bar{g} = \underline{g} = 1$, and $\bar{\Delta}(\{\pi\}, A_1) = \delta \in (0, 1)$), FRAN
   violates $\delta\,\varepsilon_C$-CSDP for every $\delta \in (0, 1)$ and $\varepsilon_C > 0$ by
   strict convexity of $\exp$.
3. `theorem2_unscaled_sensitivity_counterexample`: on $s = 3$ binary users (`sharedClone3PMF`)
   with $Z_0 = Z_1 = Z_2 = X_1^{(0)}$ and `sumQuery 3` ($f(z) = z_0 + z_1 + z_2$, $\Delta_f = 1$),
   we have `paperBoundedAgedCorr {sharedClone3PMF} 1 A hA = 2` (since $R_1 R_2 = 2$ throughout
   the support, with TV contribution $2$ at $i = 0$ and $0$ at $i \in \{1, 2\}$), while changing
   $X_1^{(0)}$ shifts $f(z)$ by $3 = 3\Delta_f$, violating
   $(\bar{\Delta}(\{\pi\}, A_1)\cdot\varepsilon_C)$-CSDP ($2\varepsilon_C$-CSDP) for every
   $\varepsilon_C > 0$ (`Yifan_CONF_v15.tex:1276, 1290`).

The repaired Theorem 2 is proved in `TightBoundTheorem`.
-/

public section

namespace Papers.arxiv_2511_18025

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

section LiteralDefinition10

/-- Product $R_1 R_2 = \frac{\Pr[x_i \mid x_{-i}, z_{-i}]}{\Pr[x_i \mid x_{-i}]} \cdot
\frac{\Pr[x_{-i} \mid x_i, z_i]}{\Pr[x_{-i} \mid x_i]}$ appearing in eqs. (711)–(716) of
Definition 10 (`def:bdtv`), omitting the third Bayes-chain factor $R_3$. -/
noncomputable def paperGProd {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳)
    (z_c : OtherUsers s i → 𝒳) (z_i : 𝒳) : ℝ :=
  ratioR1 π t A hA i ((splitUserEquiv i).symm (x_i, x_c))
      ((splitUserEquiv i).symm (z_i, z_c)) *
    ratioR2 π t A hA i ((splitUserEquiv i).symm (x_i, x_c))
      ((splitUserEquiv i).symm (z_i, z_c))

/-- Unfolding formula for `paperGProd`. -/
lemma paperGProd_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) :
    paperGProd π t A hA i =
      fun x_c x_i z_c z_i ↦
        ratioR1 π t A hA i ((splitUserEquiv i).symm (x_i, x_c))
            ((splitUserEquiv i).symm (z_i, z_c)) *
          ratioR2 π t A hA i ((splitUserEquiv i).symm (x_i, x_c))
            ((splitUserEquiv i).symm (z_i, z_c)) := by
  rfl

/-- Evaluation formula for `paperGProd`. -/
@[simp, grind =]
lemma paperGProd_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳)
    (z_c : OtherUsers s i → 𝒳) (z_i : 𝒳) :
    paperGProd π t A hA i x_c x_i z_c z_i =
      ratioR1 π t A hA i ((splitUserEquiv i).symm (x_i, x_c))
          ((splitUserEquiv i).symm (z_i, z_c)) *
        ratioR2 π t A hA i ((splitUserEquiv i).symm (x_i, x_c))
          ((splitUserEquiv i).symm (z_i, z_c)) := by
  rfl

/-- Nonnegativity of `paperGProd`. -/
lemma paperGProd_nonneg {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳)
    (z_c : OtherUsers s i → 𝒳) (z_i : 𝒳) :
    0 ≤ paperGProd π t A hA i x_c x_i z_c z_i :=
  mul_nonneg (ratioR1_nonneg _ _ _ _ _ _ _) (ratioR2_nonneg _ _ _ _ _ _ _)

/-- Upper ratio function $\bar{g}(\boldsymbol{x}_{-i}, x_i) = \sup_{\boldsymbol{z}_{-i}, z_i}
R_1 R_2$ over positive-probability aged realizations from eq. (711) of Definition 10. -/
noncomputable def paperGBar {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳) : ℝ :=
  sSup {r : ℝ | ∃ (z_c : OtherUsers s i → 𝒳) (z_i : 𝒳),
    0 < jointAgedProb π t A hA ((splitUserEquiv i).symm (x_i, x_c))
          ((splitUserEquiv i).symm (z_i, z_c)) ∧
      r = paperGProd π t A hA i x_c x_i z_c z_i}

/-- Unfolding formula for `paperGBar`. -/
lemma paperGBar_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) :
    paperGBar π t A hA i =
      fun x_c x_i ↦
        sSup {r : ℝ | ∃ (z_c : OtherUsers s i → 𝒳) (z_i : 𝒳),
          0 < jointAgedProb π t A hA ((splitUserEquiv i).symm (x_i, x_c))
                ((splitUserEquiv i).symm (z_i, z_c)) ∧
            r = paperGProd π t A hA i x_c x_i z_c z_i} := by
  rfl

/-- Evaluation formula for `paperGBar`. -/
@[grind =]
lemma paperGBar_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳) :
    paperGBar π t A hA i x_c x_i =
      sSup {r : ℝ | ∃ (z_c : OtherUsers s i → 𝒳) (z_i : 𝒳),
        0 < jointAgedProb π t A hA ((splitUserEquiv i).symm (x_i, x_c))
              ((splitUserEquiv i).symm (z_i, z_c)) ∧
          r = paperGProd π t A hA i x_c x_i z_c z_i} := by
  rfl

/-- Lower ratio function $\underline{g}(\boldsymbol{x}_{-i}, x_i) = \inf_{\boldsymbol{z}_{-i}, z_i}
R_1 R_2$ over positive-probability aged realizations from eq. (715) of Definition 10. -/
noncomputable def paperGUnder {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳) : ℝ :=
  sInf {r : ℝ | ∃ (z_c : OtherUsers s i → 𝒳) (z_i : 𝒳),
    0 < jointAgedProb π t A hA ((splitUserEquiv i).symm (x_i, x_c))
          ((splitUserEquiv i).symm (z_i, z_c)) ∧
      r = paperGProd π t A hA i x_c x_i z_c z_i}

/-- Unfolding formula for `paperGUnder`. -/
lemma paperGUnder_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) :
    paperGUnder π t A hA i =
      fun x_c x_i ↦
        sInf {r : ℝ | ∃ (z_c : OtherUsers s i → 𝒳) (z_i : 𝒳),
          0 < jointAgedProb π t A hA ((splitUserEquiv i).symm (x_i, x_c))
                ((splitUserEquiv i).symm (z_i, z_c)) ∧
            r = paperGProd π t A hA i x_c x_i z_c z_i} := by
  rfl

/-- Evaluation formula for `paperGUnder`. -/
@[grind =]
lemma paperGUnder_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳) :
    paperGUnder π t A hA i x_c x_i =
      sInf {r : ℝ | ∃ (z_c : OtherUsers s i → 𝒳) (z_i : 𝒳),
        0 < jointAgedProb π t A hA ((splitUserEquiv i).symm (x_i, x_c))
              ((splitUserEquiv i).symm (z_i, z_c)) ∧
          r = paperGProd π t A hA i x_c x_i z_c z_i} := by
  rfl

/-- Literal maximal bounded total-variation distance $\bar{\Delta}(\Lambda, \boldsymbol{A}_t)$
from Definition 10 (`def:bdtv`, eq. (705)). -/
noncomputable def paperBoundedAgedCorr {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (Λ : Set (PMF (Fin T → Fin s → 𝒳))) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) : ℝ :=
  sSup {r : ℝ | ∃ π ∈ Λ, ∃ (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i x'_i : 𝒳),
    0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) ∧
    0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x'_i, x_c)) ∧
    r = (1 / 2 : ℝ) * ∑ z_i : 𝒳,
      |paperGBar π t A hA i x_c x_i * condZ_iGivenX_i π t A hA i x_i z_i -
        paperGUnder π t A hA i x_c x'_i * condZ_iGivenX_i π t A hA i x'_i z_i|}

/-- Unfolding formula for `paperBoundedAgedCorr`. -/
lemma paperBoundedAgedCorr_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (Λ : Set (PMF (Fin T → Fin s → 𝒳))) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) :
    paperBoundedAgedCorr Λ t A hA =
      sSup {r : ℝ | ∃ π ∈ Λ, ∃ (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i x'_i : 𝒳),
        0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) ∧
        0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x'_i, x_c)) ∧
        r = (1 / 2 : ℝ) * ∑ z_i : 𝒳,
          |paperGBar π t A hA i x_c x_i * condZ_iGivenX_i π t A hA i x_i z_i -
            paperGUnder π t A hA i x_c x'_i * condZ_iGivenX_i π t A hA i x'_i z_i|} := by
  rfl

/-- Evaluation formula for `paperBoundedAgedCorr`. -/
@[grind =]
lemma paperBoundedAgedCorr_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (Λ : Set (PMF (Fin T → Fin s → 𝒳))) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) :
    paperBoundedAgedCorr Λ t A hA =
      sSup {r : ℝ | ∃ π ∈ Λ, ∃ (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i x'_i : 𝒳),
        0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) ∧
        0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x'_i, x_c)) ∧
        r = (1 / 2 : ℝ) * ∑ z_i : 𝒳,
          |paperGBar π t A hA i x_c x_i * condZ_iGivenX_i π t A hA i x_i z_i -
            paperGUnder π t A hA i x_c x'_i * condZ_iGivenX_i π t A hA i x'_i z_i|} := by
  rfl

end LiteralDefinition10

section CounterexampleHelpers

private lemma paperGBar_eq_const_of_support {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳) (c : ℝ)
    (hWit : ∃ (z_c : OtherUsers s i → 𝒳) (z_i : 𝒳),
      0 < jointAgedProb π t A hA ((splitUserEquiv i).symm (x_i, x_c))
            ((splitUserEquiv i).symm (z_i, z_c)))
    (hVal : ∀ (z_c : OtherUsers s i → 𝒳) (z_i : 𝒳),
      0 < jointAgedProb π t A hA ((splitUserEquiv i).symm (x_i, x_c))
            ((splitUserEquiv i).symm (z_i, z_c)) →
        paperGProd π t A hA i x_c x_i z_c z_i = c) :
    paperGBar π t A hA i x_c x_i = c := by
  rw [paperGBar_apply]
  refine le_antisymm (Real.sSup_le ?_ ?_) ?_
  · rintro r ⟨z_c, z_i, hz, rfl⟩
    exact (hVal z_c z_i hz).le
  · obtain ⟨z_c, z_i, hz⟩ := hWit
    exact (paperGProd_nonneg π t A hA i x_c x_i z_c z_i).trans_eq (hVal z_c z_i hz)
  · obtain ⟨z_c, z_i, hz⟩ := hWit
    exact le_csSup ⟨c, by rintro r ⟨w_c, w_i, hw, rfl⟩; exact (hVal w_c w_i hw).le⟩
      ⟨z_c, z_i, hz, (hVal z_c z_i hz).symm⟩

private lemma paperGUnder_eq_const_of_support {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳) (c : ℝ)
    (hWit : ∃ (z_c : OtherUsers s i → 𝒳) (z_i : 𝒳),
      0 < jointAgedProb π t A hA ((splitUserEquiv i).symm (x_i, x_c))
            ((splitUserEquiv i).symm (z_i, z_c)))
    (hVal : ∀ (z_c : OtherUsers s i → 𝒳) (z_i : 𝒳),
      0 < jointAgedProb π t A hA ((splitUserEquiv i).symm (x_i, x_c))
            ((splitUserEquiv i).symm (z_i, z_c)) →
        paperGProd π t A hA i x_c x_i z_c z_i = c) :
    paperGUnder π t A hA i x_c x_i = c := by
  rw [paperGUnder_apply]
  refine le_antisymm ?_ (le_csInf ?_ ?_)
  · obtain ⟨z_c, z_i, hz⟩ := hWit
    exact csInf_le ⟨c, by rintro r ⟨w_c, w_i, hw, rfl⟩; exact (hVal w_c w_i hw).symm.le⟩
      ⟨z_c, z_i, hz, (hVal z_c z_i hz).symm⟩
  · obtain ⟨z_c, z_i, hz⟩ := hWit
    exact ⟨c, z_c, z_i, hz, (hVal z_c z_i hz).symm⟩
  · rintro r ⟨z_c, z_i, hz, rfl⟩
    exact (hVal z_c z_i hz).symm.le

private lemma laplacePiMeasure_fin1_Ioi {μ b c : ℝ} (hb : 0 < b) (hμc : μ ≤ c) :
    (laplacePiMeasure (fun _ : Fin 1 ↦ μ) b).real (Set.univ.pi fun _ ↦ Set.Ioi c) =
      Real.exp ((μ - c) / b) / 2 := by
  rw [measureReal_def, laplacePiMeasure_pi, Fin.prod_univ_one]
  have hmr := TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb hμc
  rw [measureReal_def] at hmr
  simpa using hmr

private lemma not_isCSDPAt_of_measureReal_gt {𝒳 Y : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Y] {s T : ℕ} (t : Fin T) (M : (Fin T → Fin s → 𝒳) → Measure Y)
    (ε_S : ℝ) (π : PMF (Fin T → Fin s → 𝒳)) {x_t x'_t : Fin s → 𝒳}
    (hHam : HammingDistOne x_t x'_t) (hx : sliceMarginal π t x_t ≠ 0)
    (hx' : sliceMarginal π t x'_t ≠ 0) {E : Set Y} (hEm : MeasurableSet E)
    (hGt : Real.exp ε_S * (condMechanismOutput π M t x'_t hx').real E <
      (condMechanismOutput π M t x_t hx).real E) :
    ¬ IsCSDPAt t M ε_S {π} := by
  intro hCSDP
  have hInd :=
    ((isCSDPAt_iff _ _ _ _).mp hCSDP π rfl x_t x'_t hHam hx hx').approxIndistinguishableReal hEm
  have hLe : (condMechanismOutput π M t x_t hx).real E ≤
      Real.exp ε_S * (condMechanismOutput π M t x'_t hx').real E := by
    simpa [add_zero] using hInd.1
  linarith

private lemma condMechanismOutput_fran_pure_Ioi {𝒳 : Type*} [Countable 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (f : (Fin s → 𝒳) → (Fin 1 → ℝ)) {Δ ε_C : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε_C)
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (x_t : Fin s → 𝒳)
    (hx : sliceMarginal π t x_t ≠ 0) (z₀ : Fin s → 𝒳)
    (hAged : condAgedPMF π t A hA x_t hx = PMF.pure z₀) {c : ℝ} (hc : f z₀ 0 ≤ c) :
    (condMechanismOutput π (franMechanism f Δ ε_C t A hA) t x_t hx).real
        (Set.univ.pi fun _ ↦ Set.Ioi c) =
      Real.exp ((f z₀ 0 - c) / (Δ / ε_C)) / 2 := by
  rw [franMechanism_condOutput_eq_condAgedPMF, hAged, PMF.toMeasure_pure,
    Measure.dirac_bind (measurable_of_countable _), laplaceMechanism_apply]
  have hf_eq : f z₀ = fun _ : Fin 1 ↦ f z₀ 0 := by ext j; fin_cases j; rfl
  rw [hf_eq]
  exact laplacePiMeasure_fin1_Ioi (div_pos hΔ hε) hc

end CounterexampleHelpers

section Counterexamples

private def parityDBEquiv : (Fin 2 → Fin 2 → Bool) ≃ (Bool × Bool) × (Bool × Bool) where
  toFun X := ((X 1 0, X 1 1), (X 0 0, X 0 1))
  invFun p u i :=
    if u = 0 then (if i = 0 then p.2.1 else p.2.2)
    else (if i = 0 then p.1.1 else p.1.2)
  left_inv X := by ext u i; fin_cases u <;> fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private noncomputable def parityWeight (X : Fin 2 → Fin 2 → Bool) : ℝ≥0∞ :=
  if X 0 1 = xor (X 1 0) (xor (X 1 1) (X 0 0)) then 8⁻¹ else 0

private lemma parityWeight_sum : ∑ X : Fin 2 → Fin 2 → Bool, parityWeight X = 1 := by
  rw [Fintype.sum_equiv parityDBEquiv _ (fun p ↦ parityWeight (parityDBEquiv.symm p))
    (fun X ↦ by rw [parityDBEquiv.symm_apply_apply])]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, parityWeight, parityDBEquiv,
    Equiv.coe_fn_symm_mk]
  norm_num
  have h8 : (8⁻¹ : ℝ≥0∞) + 8⁻¹ + (8⁻¹ + 8⁻¹) + (8⁻¹ + 8⁻¹ + (8⁻¹ + 8⁻¹)) = 8 * 8⁻¹ := by
    ring
  rw [h8, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- Three-way parity counterexample distribution on $T = 2, s = 2$ binary databases where
$X_0^{(1)} = X_1^{(0)} \oplus X_1^{(1)} \oplus X_0^{(0)}$. -/
noncomputable def parityCounterexamplePMF : PMF (Fin 2 → Fin 2 → Bool) :=
  PMF.ofFintype parityWeight parityWeight_sum

private lemma parity_jointAgedProb_eq (A : Fin 2 → ℕ) (hA : ∀ j : Fin 2, A j ≤ (1 : Fin 2).1)
    (hA0 : A 0 = 1) (hA1 : A 1 = 1) (x_t z : Fin 2 → Bool) :
    jointAgedProb parityCounterexamplePMF 1 A hA x_t z =
      if z 1 = xor (x_t 0) (xor (x_t 1) (z 0)) then (1 / 8 : ℝ) else 0 := by
  rw [jointAgedProb_eq_sum]
  let X₀ : Fin 2 → Fin 2 → Bool := parityDBEquiv.symm ((x_t 0, x_t 1), (z 0, z 1))
  have hi0 : franAgedIndex 1 A hA 0 = 0 := Fin.ext (by simp [franAgedIndex_val, hA0])
  have hi1 : franAgedIndex 1 A hA 1 = 0 := Fin.ext (by simp [franAgedIndex_val, hA1])
  have hX₀_1 : X₀ 1 = x_t := by ext i; fin_cases i <;> rfl
  have hX₀_z : franAgedSnapshot 1 A hA X₀ = z := by
    ext i; fin_cases i <;> simp [franAgedSnapshot_apply, hi0, hi1, X₀, parityDBEquiv]
  have hEq0 : (x_t, z) = (X₀ 1, franAgedSnapshot 1 A hA X₀) := Prod.ext hX₀_1.symm hX₀_z.symm
  have hsingle : (∑ X : Fin 2 → Fin 2 → Bool,
      if (x_t, z) = (X 1, franAgedSnapshot 1 A hA X) then
        (parityCounterexamplePMF X).toReal
      else 0) = (parityCounterexamplePMF X₀).toReal := by
    refine (Finset.sum_eq_single
      (f := fun X : Fin 2 → Fin 2 → Bool ↦
        if (x_t, z) = (X 1, franAgedSnapshot 1 A hA X) then
          (parityCounterexamplePMF X).toReal
        else 0)
      X₀ (fun Y _ hY ↦ ?_) (fun h ↦ absurd (Finset.mem_univ X₀) h)).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd hEq0 h)
    split_ifs with hEq
    · exfalso
      apply hY
      have h1 := (Prod.ext_iff.mp hEq).1
      have h2 := (Prod.ext_iff.mp hEq).2
      ext u i
      fin_cases u <;> fin_cases i
      · have h0 := congrFun h2 0
        simpa [franAgedSnapshot_apply, hi0, X₀, parityDBEquiv] using h0.symm
      · have h0 := congrFun h2 1
        simpa [franAgedSnapshot_apply, hi1, X₀, parityDBEquiv] using h0.symm
      · exact (congrFun h1 0).symm
      · exact (congrFun h1 1).symm
    · rfl
  rw [hsingle]
  have hval : parityCounterexamplePMF X₀ =
      if z 1 = xor (x_t 0) (xor (x_t 1) (z 0)) then 8⁻¹ else 0 := rfl
  rw [hval]
  split_ifs <;> norm_num

private def fin2BoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun z := (z 0, z 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv z := by ext i; fin_cases i <;> rfl
  right_inv _ := by ext <;> rfl

private lemma parity_sliceMarginalReal_eq (x_t : Fin 2 → Bool) :
    sliceMarginalReal parityCounterexamplePMF 1 x_t = 1 / 4 := by
  let A : Fin 2 → ℕ := fun _ ↦ 1
  have hA : ∀ j : Fin 2, A j ≤ (1 : Fin 2).1 := fun _ ↦ le_rfl
  rw [← sum_jointAgedProb_eq_sliceMarginalReal parityCounterexamplePMF 1 A hA x_t]
  simp_rw [parity_jointAgedProb_eq A hA rfl rfl]
  trans ∑ p : Bool × Bool,
      if p.2 = xor (x_t 0) (xor (x_t 1) p.1) then (1 / 8 : ℝ) else 0
  · exact Fintype.sum_equiv fin2BoolEquiv _ _ (fun _ ↦ rfl)
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  cases x_t 0 <;> cases x_t 1 <;> norm_num

private lemma parity_probX_i_eq (i : Fin 2) (x_i : Bool) :
    probX_i parityCounterexamplePMF 1 i x_i = 1 / 2 := by
  rw [probX_i_apply]
  simp_rw [parity_sliceMarginalReal_eq]
  have hcard : Fintype.card (OtherUsers 2 i → Bool) = 2 := by
    fin_cases i <;> decide
  simp [hcard]
  norm_num

private lemma parity_probX_compl_eq (i : Fin 2) (x_c : OtherUsers 2 i → Bool) :
    probX_compl parityCounterexamplePMF 1 i x_c = 1 / 2 := by
  rw [probX_compl_apply]
  simp_rw [parity_sliceMarginalReal_eq, Fintype.sum_bool]
  norm_num

private lemma parity_probX_tZ_i_eq (A : Fin 2 → ℕ) (hA : ∀ j : Fin 2, A j ≤ (1 : Fin 2).1)
    (hA0 : A 0 = 1) (hA1 : A 1 = 1) (i : Fin 2) (x_t : Fin 2 → Bool) (z_i : Bool) :
    probX_tZ_i parityCounterexamplePMF 1 A hA i x_t z_i = 1 / 8 := by
  rw [probX_tZ_i_apply]
  simp_rw [parity_jointAgedProb_eq A hA hA0 hA1]
  fin_cases i
  · let e : (OtherUsers 2 0 → Bool) ≃ Bool :=
      ⟨fun f ↦ f ⟨1, by decide⟩, fun b _ ↦ b,
       fun f ↦ by
         ext ⟨k, hk⟩
         fin_cases k
         · exact absurd rfl hk
         · rfl,
       fun _ ↦ rfl⟩
    refine (Fintype.sum_equiv e _
      (fun b ↦ if b = xor (x_t 0) (xor (x_t 1) z_i) then (1 / 8 : ℝ) else 0) fun f ↦ ?_).trans ?_
    · have h0 : (splitUserEquiv (0 : Fin 2)).symm (z_i, f) 0 = z_i :=
        splitUserEquiv_symm_apply_self 0 z_i f
      have h1 : (splitUserEquiv (0 : Fin 2)).symm (z_i, f) 1 = e f :=
        splitUserEquiv_symm_apply_ne 0 z_i f (j := 1) (by decide)
      change (if (splitUserEquiv (0 : Fin 2)).symm (z_i, f) 1 =
          xor (x_t 0) (xor (x_t 1) ((splitUserEquiv (0 : Fin 2)).symm (z_i, f) 0)) then
        (1 / 8 : ℝ) else 0) =
        if e f = xor (x_t 0) (xor (x_t 1) z_i) then (1 / 8 : ℝ) else 0
      rw [h0, h1]
    · simp only [Fintype.sum_bool]
      cases x_t 0 <;> cases x_t 1 <;> cases z_i <;> norm_num
  · let e : (OtherUsers 2 1 → Bool) ≃ Bool :=
      ⟨fun f ↦ f ⟨0, by decide⟩, fun b _ ↦ b,
       fun f ↦ by
         ext ⟨k, hk⟩
         fin_cases k
         · rfl
         · exact absurd rfl hk,
       fun _ ↦ rfl⟩
    refine (Fintype.sum_equiv e _
      (fun b ↦ if z_i = xor (x_t 0) (xor (x_t 1) b) then (1 / 8 : ℝ) else 0) fun f ↦ ?_).trans ?_
    · have h1 : (splitUserEquiv (1 : Fin 2)).symm (z_i, f) 1 = z_i :=
        splitUserEquiv_symm_apply_self 1 z_i f
      have h0 : (splitUserEquiv (1 : Fin 2)).symm (z_i, f) 0 = e f :=
        splitUserEquiv_symm_apply_ne 1 z_i f (j := 0) (by decide)
      change (if (splitUserEquiv (1 : Fin 2)).symm (z_i, f) 1 =
          xor (x_t 0) (xor (x_t 1) ((splitUserEquiv (1 : Fin 2)).symm (z_i, f) 0)) then
        (1 / 8 : ℝ) else 0) =
        if z_i = xor (x_t 0) (xor (x_t 1) (e f)) then (1 / 8 : ℝ) else 0
      rw [h0, h1]
    · simp only [Fintype.sum_bool]
      cases x_t 0 <;> cases x_t 1 <;> cases z_i <;> norm_num

private lemma parity_probX_tZ_compl_eq (A : Fin 2 → ℕ) (hA : ∀ j : Fin 2, A j ≤ (1 : Fin 2).1)
    (hA0 : A 0 = 1) (hA1 : A 1 = 1) (i : Fin 2) (x_t : Fin 2 → Bool)
    (z_c : OtherUsers 2 i → Bool) :
    probX_tZ_compl parityCounterexamplePMF 1 A hA i x_t z_c = 1 / 8 := by
  rw [probX_tZ_compl_apply]
  simp_rw [parity_jointAgedProb_eq A hA hA0 hA1, Fintype.sum_bool]
  fin_cases i
  · have h0t : (splitUserEquiv (0 : Fin 2)).symm (true, z_c) 0 = true :=
      splitUserEquiv_symm_apply_self 0 true z_c
    have h0f : (splitUserEquiv (0 : Fin 2)).symm (false, z_c) 0 = false :=
      splitUserEquiv_symm_apply_self 0 false z_c
    have h1t : (splitUserEquiv (0 : Fin 2)).symm (true, z_c) 1 = z_c ⟨1, by decide⟩ :=
      splitUserEquiv_symm_apply_ne 0 true z_c (j := 1) (by decide)
    have h1f : (splitUserEquiv (0 : Fin 2)).symm (false, z_c) 1 = z_c ⟨1, by decide⟩ :=
      splitUserEquiv_symm_apply_ne 0 false z_c (j := 1) (by decide)
    change ((if (splitUserEquiv (0 : Fin 2)).symm (true, z_c) 1 =
        xor (x_t 0) (xor (x_t 1) ((splitUserEquiv (0 : Fin 2)).symm (true, z_c) 0)) then
      (1 / 8 : ℝ) else 0) +
      if (splitUserEquiv (0 : Fin 2)).symm (false, z_c) 1 =
        xor (x_t 0) (xor (x_t 1) ((splitUserEquiv (0 : Fin 2)).symm (false, z_c) 0)) then
      (1 / 8 : ℝ) else 0) = 1 / 8
    rw [h0t, h0f, h1t, h1f]
    cases x_t 0 <;> cases x_t 1 <;> cases z_c ⟨1, by decide⟩ <;> norm_num
  · have h1t : (splitUserEquiv (1 : Fin 2)).symm (true, z_c) 1 = true :=
      splitUserEquiv_symm_apply_self 1 true z_c
    have h1f : (splitUserEquiv (1 : Fin 2)).symm (false, z_c) 1 = false :=
      splitUserEquiv_symm_apply_self 1 false z_c
    have h0t : (splitUserEquiv (1 : Fin 2)).symm (true, z_c) 0 = z_c ⟨0, by decide⟩ :=
      splitUserEquiv_symm_apply_ne 1 true z_c (j := 0) (by decide)
    have h0f : (splitUserEquiv (1 : Fin 2)).symm (false, z_c) 0 = z_c ⟨0, by decide⟩ :=
      splitUserEquiv_symm_apply_ne 1 false z_c (j := 0) (by decide)
    change ((if (splitUserEquiv (1 : Fin 2)).symm (true, z_c) 1 =
        xor (x_t 0) (xor (x_t 1) ((splitUserEquiv (1 : Fin 2)).symm (true, z_c) 0)) then
      (1 / 8 : ℝ) else 0) +
      if (splitUserEquiv (1 : Fin 2)).symm (false, z_c) 1 =
        xor (x_t 0) (xor (x_t 1) ((splitUserEquiv (1 : Fin 2)).symm (false, z_c) 0)) then
      (1 / 8 : ℝ) else 0) = 1 / 8
    rw [h1t, h1f, h0t, h0f]
    cases x_t 0 <;> cases x_t 1 <;> cases z_c ⟨0, by decide⟩ <;> norm_num

private lemma parity_probX_iZ_i_eq (A : Fin 2 → ℕ) (hA : ∀ j : Fin 2, A j ≤ (1 : Fin 2).1)
    (hA0 : A 0 = 1) (hA1 : A 1 = 1) (i : Fin 2) (x_i z_i : Bool) :
    probX_iZ_i parityCounterexamplePMF 1 A hA i x_i z_i = 1 / 4 := by
  rw [probX_iZ_i_apply]
  simp_rw [parity_probX_tZ_i_eq A hA hA0 hA1]
  have hcard : Fintype.card (OtherUsers 2 i → Bool) = 2 := by fin_cases i <;> decide
  simp [hcard]
  norm_num

private lemma parity_probX_complZ_compl_eq (A : Fin 2 → ℕ) (hA : ∀ j : Fin 2, A j ≤ (1 : Fin 2).1)
    (hA0 : A 0 = 1) (hA1 : A 1 = 1) (i : Fin 2) (x_c z_c : OtherUsers 2 i → Bool) :
    probX_complZ_compl parityCounterexamplePMF 1 A hA i x_c z_c = 1 / 4 := by
  rw [probX_complZ_compl_apply]
  simp_rw [parity_probX_tZ_compl_eq A hA hA0 hA1, Fintype.sum_bool]
  norm_num

private lemma parity_ratioR1_R2_eq_one (A : Fin 2 → ℕ) (hA : ∀ j : Fin 2, A j ≤ (1 : Fin 2).1)
    (hA0 : A 0 = 1) (hA1 : A 1 = 1) (i : Fin 2) (x_t z : Fin 2 → Bool) :
    ratioR1 parityCounterexamplePMF 1 A hA i x_t z = 1 ∧
      ratioR2 parityCounterexamplePMF 1 A hA i x_t z = 1 := by
  simp only [ratioR1_apply, condX_iGivenX_complZ_compl_apply, condX_iGivenX_compl_apply,
    ratioR2_apply, condX_complGivenX_iZ_i_apply, condX_complGivenX_i_apply,
    parity_probX_tZ_compl_eq A hA hA0 hA1, parity_probX_complZ_compl_eq A hA hA0 hA1,
    parity_sliceMarginalReal_eq, parity_probX_compl_eq,
    parity_probX_tZ_i_eq A hA hA0 hA1, parity_probX_iZ_i_eq A hA hA0 hA1,
    parity_probX_i_eq]
  norm_num

private lemma parity_paperBoundedAgedCorr_eq_zero :
    let A : Fin 2 → ℕ := fun _ ↦ 1
    let hA : ∀ j : Fin 2, A j ≤ (1 : Fin 2).1 := fun _ ↦ le_rfl
    paperBoundedAgedCorr {parityCounterexamplePMF} 1 A hA = 0 := by
  intro A hA
  have hG : ∀ (i : Fin 2) (x_c : OtherUsers 2 i → Bool) (x_i : Bool),
      paperGBar parityCounterexamplePMF 1 A hA i x_c x_i = 1 ∧
        paperGUnder parityCounterexamplePMF 1 A hA i x_c x_i = 1 := by
    intro i x_c x_i
    have hWit : ∃ (z_c : OtherUsers 2 i → Bool) (z_i : Bool),
        0 < jointAgedProb parityCounterexamplePMF 1 A hA ((splitUserEquiv i).symm (x_i, x_c))
              ((splitUserEquiv i).symm (z_i, z_c)) := by
      let x_t := (splitUserEquiv i).symm (x_i, x_c)
      let z : Fin 2 → Bool := fun j ↦ if j = 0 then false else xor (x_t 0) (x_t 1)
      refine ⟨(splitUserEquiv i z).2, z i, ?_⟩
      rw [splitUserEquiv_symm_fst_snd, parity_jointAgedProb_eq A hA rfl rfl]
      have hz_eq : z 1 = xor (x_t 0) (xor (x_t 1) (z 0)) := by
        dsimp only [z]
        cases x_t 0 <;> cases x_t 1 <;> rfl
      split_ifs with hEq
      · norm_num
      · exact absurd hz_eq hEq
    have hVal : ∀ (z_c : OtherUsers 2 i → Bool) (z_i : Bool),
        0 < jointAgedProb parityCounterexamplePMF 1 A hA ((splitUserEquiv i).symm (x_i, x_c))
              ((splitUserEquiv i).symm (z_i, z_c)) →
          paperGProd parityCounterexamplePMF 1 A hA i x_c x_i z_c z_i = 1 := by
      intro z_c z_i _
      rw [paperGProd_apply, (parity_ratioR1_R2_eq_one A hA rfl rfl _ _ _).1,
        (parity_ratioR1_R2_eq_one A hA rfl rfl _ _ _).2, mul_one]
    exact ⟨paperGBar_eq_const_of_support _ _ _ _ _ _ _ 1 hWit hVal,
      paperGUnder_eq_const_of_support _ _ _ _ _ _ _ 1 hWit hVal⟩
  rw [paperBoundedAgedCorr_apply]
  refine le_antisymm (Real.sSup_le ?_ le_rfl) ?_
  · rintro r ⟨π, hπ, i, x_c, x_i, x'_i, _, _, rfl⟩
    rw [Set.mem_singleton_iff] at hπ
    subst hπ
    simp only [(hG i x_c x_i).1, (hG i x_c x'_i).2, condZ_iGivenX_i_apply,
      parity_probX_iZ_i_eq A hA rfl rfl, parity_probX_i_eq, one_mul, sub_self, abs_zero,
      Finset.sum_const_zero, mul_zero, le_rfl]
  · let x_c : OtherUsers 2 0 → Bool := fun _ ↦ false
    refine le_csSup ⟨0, by
      rintro r ⟨π, hπ, i, x_c', x_i', x''_i, _, _, rfl⟩
      rw [Set.mem_singleton_iff] at hπ; subst hπ
      simp only [(hG i x_c' x_i').1, (hG i x_c' x''_i).2, condZ_iGivenX_i_apply,
        parity_probX_iZ_i_eq A hA rfl rfl, parity_probX_i_eq, one_mul, sub_self, abs_zero,
        Finset.sum_const_zero, mul_zero, le_rfl]⟩
      ⟨parityCounterexamplePMF, rfl, 0, x_c, false, false, ?_, ?_, ?_⟩
    · rw [parity_sliceMarginalReal_eq]; norm_num
    · rw [parity_sliceMarginalReal_eq]; norm_num
    · simp only [(hG 0 x_c false).1, (hG 0 x_c false).2, condZ_iGivenX_i_apply,
        parity_probX_iZ_i_eq A hA rfl rfl, parity_probX_i_eq, one_mul, sub_self, abs_zero,
        Finset.sum_const_zero, mul_zero]

/-- **Counterexample 1 to literal Theorem 2 (`thm:tight`, omitted $R_3$ factor)**:
On $s = 2$ binary users at $t = 1$ with AoI $A = (1, 1)$ and query `sumQuery 2` (sensitivity $1$),
the 3-way parity prior `parityCounterexamplePMF` satisfies $R_1 = R_2 = 1$ identically everywhere
($\bar{g} = \underline{g} = 1$) and $\Pr[z_i \mid x_i] = 1/2$, so
$\bar{\Delta}(\{\pi\}, A_1) = 0$. Yet $R_3 \in \{0, 2\}$ couples $Z_1$ to $X_1^{(0)}$, so for every
$\varepsilon_C > 0$, FRAN violates $(\bar{\Delta}(\{\pi\}, A_1) \cdot \varepsilon_C)$-CSDP. -/
theorem theorem2_omitted_r3_counterexample {ε_C : ℝ} (hε : 0 < ε_C) :
    let A : Fin 2 → ℕ := fun _ ↦ 1
    let hA : ∀ j : Fin 2, A j ≤ (1 : Fin 2).1 := fun _ ↦ le_rfl
    exactSliceSensitivity 1 (sumQuery 2) = 1 ∧
      (∀ (i : Fin 2) (x_t z : Fin 2 → Bool),
        ratioR1 parityCounterexamplePMF 1 A hA i x_t z = 1 ∧
          ratioR2 parityCounterexamplePMF 1 A hA i x_t z = 1) ∧
      paperBoundedAgedCorr {parityCounterexamplePMF} 1 A hA = 0 ∧
      ¬ IsCSDPAt 1 (franMechanism (sumQuery 2) 1 ε_C 1 A hA)
        (paperBoundedAgedCorr {parityCounterexamplePMF} 1 A hA * ε_C)
        {parityCounterexamplePMF} := by
  intro A hA
  have hs1 : exactSliceSensitivity 1 (sumQuery 2) = 1 := by
    simpa using sumQuery_exactSliceSensitivity (s := 2) (k := 1) (by decide)
  have hR12 := parity_ratioR1_R2_eq_one A hA rfl rfl
  have hCorr : paperBoundedAgedCorr {parityCounterexamplePMF} 1 A hA = 0 :=
    parity_paperBoundedAgedCorr_eq_zero
  refine ⟨hs1, hR12, hCorr, ?_⟩
  rw [hCorr, zero_mul]
  let x_ff : Fin 2 → Bool := fun _ ↦ false
  let x_tf : Fin 2 → Bool := fun i ↦ if i = 0 then true else false
  have hx_ff : sliceMarginal parityCounterexamplePMF 1 x_ff ≠ 0 := by
    intro h0
    have h := parity_sliceMarginalReal_eq x_ff
    rw [sliceMarginalReal_apply, h0, ENNReal.toReal_zero] at h
    norm_num at h
  have hx_tf : sliceMarginal parityCounterexamplePMF 1 x_tf ≠ 0 := by
    intro h0
    have h := parity_sliceMarginalReal_eq x_tf
    rw [sliceMarginalReal_apply, h0, ENNReal.toReal_zero] at h
    norm_num at h
  have hHam : HammingDistOne x_ff x_tf :=
    (hammingDistOne_iff _ _).mpr ⟨0, by simp [x_ff, x_tf], fun i hi ↦ by
      fin_cases i
      · exact absurd rfl hi
      · simp [x_ff, x_tf]⟩
  let E : Set (Fin 1 → ℝ) := Set.univ.pi fun _ ↦ Set.Ioi (2 : ℝ)
  have hEm : MeasurableSet E := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi (a := (2 : ℝ))
  have hb : 0 < (1 : ℝ) / ε_C := one_div_pos.mpr hε
  have hAged_ff : ∀ z : Fin 2 → Bool,
      ((condDatabasePMF parityCounterexamplePMF 1 x_ff hx_ff).map
        (franAgedSnapshot 1 A hA) z).toReal = if z 1 = z 0 then (1 / 2 : ℝ) else 0 := by
    intro z
    rw [condAgedMap_toReal_eq, parity_jointAgedProb_eq A hA rfl rfl, parity_sliceMarginalReal_eq]
    simp only [x_ff, Bool.false_xor]
    split_ifs <;> norm_num
  have hAged_tf : ∀ z : Fin 2 → Bool,
      ((condDatabasePMF parityCounterexamplePMF 1 x_tf hx_tf).map
        (franAgedSnapshot 1 A hA) z).toReal = if z 1 = !(z 0) then (1 / 2 : ℝ) else 0 := by
    intro z
    rw [condAgedMap_toReal_eq, parity_jointAgedProb_eq A hA rfl rfl, parity_sliceMarginalReal_eq]
    simp only [x_tf, ↓reduceIte, one_ne_zero, Bool.false_xor, Bool.true_xor]
    split_ifs <;> norm_num
  have hOut_ff : (condMechanismOutput parityCounterexamplePMF
      (franMechanism (sumQuery 2) 1 ε_C 1 A hA) 1 x_ff hx_ff).real E =
      (1 + Real.exp (-2 * ε_C)) / 4 := by
    rw [franMechanism_condOutput_eq_condAgedPMF, measureReal_def,
      Measure.bind_apply hEm (measurable_of_countable _).aemeasurable, lintegral_fintype]
    have hsum : (∑ z : Fin 2 → Bool,
        laplaceMechanism (sumQuery 2) 1 ε_C z E *
          (condAgedPMF parityCounterexamplePMF 1 A hA x_ff hx_ff).toMeasure {z}) =
        ENNReal.ofReal ((1 + Real.exp (-2 * ε_C)) / 4) := by
      have hterm : ∀ z : Fin 2 → Bool,
          laplaceMechanism (sumQuery 2) 1 ε_C z E *
            (condAgedPMF parityCounterexamplePMF 1 A hA x_ff hx_ff).toMeasure {z} =
            ENNReal.ofReal ((((condDatabasePMF parityCounterexamplePMF 1 x_ff hx_ff).map
              (franAgedSnapshot 1 A hA) z).toReal) *
              (laplaceMechanism (sumQuery 2) 1 ε_C z).real E) := fun z ↦ by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), condAgedPMF_def,
          measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
          ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]
      simp_rw [hterm, hAged_ff]
      trans ∑ p : Bool × Bool,
          ENNReal.ofReal ((if p.2 = p.1 then (1 / 2 : ℝ) else 0) *
            (laplaceMechanism (sumQuery 2) 1 ε_C (fin2BoolEquiv.symm p)).real E)
      · exact Fintype.sum_equiv fin2BoolEquiv _ _
          (fun z ↦ by rw [fin2BoolEquiv.symm_apply_apply]; rfl)
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      have h00 : (laplaceMechanism (sumQuery 2) 1 ε_C
          (fin2BoolEquiv.symm (false, false))).real E =
          Real.exp (-2 * ε_C) / 2 := by
        rw [laplaceMechanism_apply]
        have hf0 : sumQuery 2 (fin2BoolEquiv.symm (false, false)) =
            fun _ : Fin 1 ↦ (0 : ℝ) := by
          ext j; fin_cases j; simp [sumQuery_apply, fin2BoolEquiv]
        rw [hf0, laplacePiMeasure_fin1_Ioi hb (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; field_simp [hε.ne']; ring_nf
      have h11 : (laplaceMechanism (sumQuery 2) 1 ε_C
          (fin2BoolEquiv.symm (true, true))).real E = 1 / 2 := by
        rw [laplaceMechanism_apply]
        have hf2 : sumQuery 2 (fin2BoolEquiv.symm (true, true)) =
            fun _ : Fin 1 ↦ (2 : ℝ) := by
          ext j; fin_cases j; simp [sumQuery_apply, fin2BoolEquiv]
        rw [hf2, laplacePiMeasure_fin1_Ioi hb (le_rfl : (2 : ℝ) ≤ 2)]
        norm_num
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, zero_mul, ENNReal.ofReal_zero,
        add_zero, zero_add, h00, h11]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    rw [hsum, ENNReal.toReal_ofReal (by positivity)]
  have hOut_tf : (condMechanismOutput parityCounterexamplePMF
      (franMechanism (sumQuery 2) 1 ε_C 1 A hA) 1 x_tf hx_tf).real E =
      Real.exp (-ε_C) / 2 := by
    rw [franMechanism_condOutput_eq_condAgedPMF, measureReal_def,
      Measure.bind_apply hEm (measurable_of_countable _).aemeasurable, lintegral_fintype]
    have hsum : (∑ z : Fin 2 → Bool,
        laplaceMechanism (sumQuery 2) 1 ε_C z E *
          (condAgedPMF parityCounterexamplePMF 1 A hA x_tf hx_tf).toMeasure {z}) =
        ENNReal.ofReal (Real.exp (-ε_C) / 2) := by
      have hterm : ∀ z : Fin 2 → Bool,
          laplaceMechanism (sumQuery 2) 1 ε_C z E *
            (condAgedPMF parityCounterexamplePMF 1 A hA x_tf hx_tf).toMeasure {z} =
            ENNReal.ofReal ((((condDatabasePMF parityCounterexamplePMF 1 x_tf hx_tf).map
              (franAgedSnapshot 1 A hA) z).toReal) *
              (laplaceMechanism (sumQuery 2) 1 ε_C z).real E) := fun z ↦ by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), condAgedPMF_def,
          measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
          ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]
      simp_rw [hterm, hAged_tf]
      trans ∑ p : Bool × Bool,
          ENNReal.ofReal ((if p.2 = !p.1 then (1 / 2 : ℝ) else 0) *
            (laplaceMechanism (sumQuery 2) 1 ε_C (fin2BoolEquiv.symm p)).real E)
      · exact Fintype.sum_equiv fin2BoolEquiv _ _
          (fun z ↦ by rw [fin2BoolEquiv.symm_apply_apply]; rfl)
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      have h01 : (laplaceMechanism (sumQuery 2) 1 ε_C
          (fin2BoolEquiv.symm (false, true))).real E =
          Real.exp (-ε_C) / 2 := by
        rw [laplaceMechanism_apply]
        have hf1 : sumQuery 2 (fin2BoolEquiv.symm (false, true)) =
            fun _ : Fin 1 ↦ (1 : ℝ) := by
          ext j; fin_cases j; simp [sumQuery_apply, fin2BoolEquiv]
        rw [hf1, laplacePiMeasure_fin1_Ioi hb (by norm_num : (1 : ℝ) ≤ 2)]
        congr 1; field_simp [hε.ne']; ring_nf
      have h10 : (laplaceMechanism (sumQuery 2) 1 ε_C
          (fin2BoolEquiv.symm (true, false))).real E =
          Real.exp (-ε_C) / 2 := by
        rw [laplaceMechanism_apply]
        have hf1 : sumQuery 2 (fin2BoolEquiv.symm (true, false)) =
            fun _ : Fin 1 ↦ (1 : ℝ) := by
          ext j; fin_cases j; simp [sumQuery_apply, fin2BoolEquiv]
        rw [hf1, laplacePiMeasure_fin1_Ioi hb (by norm_num : (1 : ℝ) ≤ 2)]
        congr 1; field_simp [hε.ne']; ring_nf
      simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        zero_mul, ENNReal.ofReal_zero, add_zero, zero_add, h01, h10]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    rw [hsum, ENNReal.toReal_ofReal (by positivity)]
  refine not_isCSDPAt_of_measureReal_gt 1 _ 0 parityCounterexamplePMF hHam hx_ff hx_tf hEm ?_
  rw [hOut_ff, hOut_tf, Real.exp_zero, one_mul]
  have hlt1 : Real.exp (-ε_C) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hε)
  have hexp2 : Real.exp (-2 * ε_C) = Real.exp (-ε_C) * Real.exp (-ε_C) := by
    rw [← Real.exp_add]; ring_nf
  have hsq : 0 < (1 - Real.exp (-ε_C)) ^ 2 := sq_pos_of_pos (sub_pos.mpr hlt1)
  linarith [show (1 - Real.exp (-ε_C)) ^ 2 = 1 + Real.exp (-2 * ε_C) - 2 * Real.exp (-ε_C) by
    rw [hexp2]; ring]

private def fin1BoolEquiv : (Fin 1 → Bool) ≃ Bool where
  toFun z := z 0
  invFun b _ := b
  left_inv z := by ext i; fin_cases i; rfl
  right_inv _ := rfl

/-- Single-user binary Markov counterexample distribution on $T = 2, s = 1$ with
$\Pr[X_1 = 1] = 1/2$, $\Pr[X_0 = 1 \mid X_1 = 1] = \delta$, and $\Pr[X_0 = 0 \mid X_1 = 0] = 1$. -/
noncomputable def singleUserDeltaPMF {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    PMF (Fin 2 → Fin 1 → Bool) :=
  PMF.ofFintype
    (fun X ↦
      if X 1 0 then
        (if X 0 0 then 2⁻¹ * ENNReal.ofReal δ else 2⁻¹ * ENNReal.ofReal (1 - δ))
      else
        (if X 0 0 then 0 else 2⁻¹))
    (by
      let e : (Fin 2 → Fin 1 → Bool) ≃ Bool × Bool :=
        ⟨fun X ↦ (X 0 0, X 1 0), fun b u _ ↦ if u = 0 then b.1 else b.2,
         fun X ↦ by ext u i; fin_cases u <;> fin_cases i <;> rfl,
         fun _ ↦ by ext <;> rfl⟩
      trans ∑ p : Bool × Bool,
          if p.2 then (if p.1 then 2⁻¹ * ENNReal.ofReal δ else 2⁻¹ * ENNReal.ofReal (1 - δ))
          else (if p.1 then 0 else 2⁻¹)
      · exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_zero]
      rw [← add_assoc, ← mul_add, ← ENNReal.ofReal_add hδ₀.le (sub_nonneg.mpr hδ₁.le),
        add_sub_cancel, ENNReal.ofReal_one, mul_one, ENNReal.inv_two_add_inv_two])

/-- **Counterexample 2 to literal Theorem 2 (`thm:tight`, linear vs.
$\ln(1 + \delta(e^{\varepsilon_C}-1))$)**:
Even when $s = 1$ (so there are no other users $x_{-i}$, $R_1 = R_2 = R_3 = 1$,
$\bar{g} = \underline{g} = 1$, and $\bar{\Delta}(\{\pi\}, A_1) = \delta \in (0, 1)$), literal
Theorem 2 predicts $\bar{\Delta}\,\varepsilon_C = \delta\,\varepsilon_C <
\ln(1 + \delta(e^{\varepsilon_C} - 1))$, which FRAN violates for every $\delta \in (0, 1)$ and
$\varepsilon_C > 0$. -/
theorem theorem2_linear_vs_logexp_counterexample {δ ε_C : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hε : 0 < ε_C) :
    let A : Fin 1 → ℕ := fun _ ↦ 1
    let hA : ∀ j : Fin 1, A j ≤ (1 : Fin 2).1 := fun _ ↦ le_rfl
    let π := singleUserDeltaPMF hδ₀ hδ₁
    exactSliceSensitivity 1 (sumQuery 1) = 1 ∧
      paperBoundedAgedCorr {π} 1 A hA = δ ∧
      paperBoundedAgedCorr {π} 1 A hA * ε_C < Real.log (1 + δ * (Real.exp ε_C - 1)) ∧
      ¬ IsCSDPAt 1 (franMechanism (sumQuery 1) 1 ε_C 1 A hA)
        (paperBoundedAgedCorr {π} 1 A hA * ε_C) {π} := by
  dsimp only
  let A : Fin 1 → ℕ := fun _ ↦ 1
  have hA : ∀ j : Fin 1, A j ≤ (1 : Fin 2).1 := fun _ ↦ le_rfl
  let π := singleUserDeltaPMF hδ₀ hδ₁
  have hs1 : exactSliceSensitivity 1 (sumQuery 1) = 1 := by
    simpa using sumQuery_exactSliceSensitivity (s := 1) (k := 1) le_rfl
  let x_t : Fin 1 → Bool := fun _ ↦ true
  let x_f : Fin 1 → Bool := fun _ ↦ false
  have hJoint : ∀ (u z : Fin 1 → Bool),
      jointAgedProb π 1 A hA u z =
        if u 0 then (if z 0 then δ / 2 else (1 - δ) / 2) else (if z 0 then 0 else 1 / 2) := by
    intro u z
    rw [jointAgedProb_eq_sum]
    let X₀ : Fin 2 → Fin 1 → Bool := fun s' _ ↦ if s' = 0 then z 0 else u 0
    have h1 : X₀ 1 = u := by ext i; fin_cases i; rfl
    have hi0 : franAgedIndex 1 A hA 0 = 0 := Fin.ext (by simp [franAgedIndex_val, A])
    have h2 : franAgedSnapshot 1 A hA X₀ = z := by
      ext i; fin_cases i; simp [franAgedSnapshot_apply, hi0, X₀]
    have hEq0 : (u, z) = (X₀ 1, franAgedSnapshot 1 A hA X₀) := Prod.ext h1.symm h2.symm
    have hsingle : (∑ X : Fin 2 → Fin 1 → Bool,
        if (u, z) = (X 1, franAgedSnapshot 1 A hA X) then (π X).toReal else 0) =
        (π X₀).toReal := by
      refine (Finset.sum_eq_single
        (f := fun X : Fin 2 → Fin 1 → Bool ↦
          if (u, z) = (X 1, franAgedSnapshot 1 A hA X) then (π X).toReal else 0)
        X₀ (fun Y _ hY ↦ ?_) (fun h ↦ absurd (Finset.mem_univ X₀) h)).trans
        (ite_eq_left_iff.mpr fun h ↦ absurd hEq0 h)
      split_ifs with hEq
      · exfalso; apply hY
        have h1' := (Prod.ext_iff.mp hEq).1
        have h2' := (Prod.ext_iff.mp hEq).2
        ext s' i; fin_cases s' <;> fin_cases i
        · have h0 := congrFun h2' 0
          simpa [franAgedSnapshot_apply, hi0, X₀] using h0.symm
        · exact (congrFun h1' 0).symm
      · rfl
    rw [hsingle]
    simp only [π, singleUserDeltaPMF, PMF.ofFintype_apply, X₀, one_ne_zero, ↓reduceIte]
    cases u 0 <;> cases z 0 <;>
      simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ₀.le,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hδ₁.le)] <;> ring
  have hMarg : ∀ u : Fin 1 → Bool, sliceMarginalReal π 1 u = 1 / 2 := by
    intro u
    rw [← sum_jointAgedProb_eq_sliceMarginalReal π 1 A hA u]
    trans ∑ b : Bool,
        if u 0 then (if b then δ / 2 else (1 - δ) / 2) else (if b then 0 else 1 / 2)
    · exact Fintype.sum_equiv fin1BoolEquiv _ _ (fun z ↦ by rw [hJoint]; rfl)
    rw [Fintype.sum_bool]
    cases u 0 <;> norm_num
    ring
  have hSub : Subsingleton (OtherUsers 1 0 → Bool) :=
    ⟨fun a b ↦ funext fun ⟨k, hk⟩ ↦ absurd (Fin.eq_zero k) hk⟩
  have hProbXi : ∀ b : Bool, probX_i π 1 0 b = 1 / 2 := by
    intro b
    rw [probX_i_apply, Finset.sum_eq_single default
      (fun x _ hx ↦ absurd (Subsingleton.elim x default) hx) (by simp)]
    exact hMarg _
  have hProbXc : ∀ xc : OtherUsers 1 0 → Bool, probX_compl π 1 0 xc = 1 := by
    intro xc
    rw [probX_compl_apply, Fintype.sum_bool, hMarg, hMarg]
    norm_num
  have hProbXiZi : ∀ b z₀ : Bool,
      probX_iZ_i π 1 A hA 0 b z₀ =
        if b then (if z₀ then δ / 2 else (1 - δ) / 2) else (if z₀ then 0 else 1 / 2) := by
    intro b z₀
    rw [probX_iZ_i_apply,
      Finset.sum_eq_single default (fun x _ hx ↦ absurd (Subsingleton.elim x default) hx) (by simp),
      probX_tZ_i_apply,
      Finset.sum_eq_single default (fun x _ hx ↦ absurd (Subsingleton.elim x default) hx) (by simp),
      hJoint]
    simp [splitUserEquiv_symm_apply_self]
  have hProbXcZc : ∀ xc zc : OtherUsers 1 0 → Bool,
      probX_complZ_compl π 1 A hA 0 xc zc = 1 := by
    intro xc zc
    rw [probX_complZ_compl_apply, Fintype.sum_bool]
    simp only [probX_tZ_compl_apply, Fintype.sum_bool, hJoint, splitUserEquiv_symm_apply_self]
    norm_num; ring
  have hG : ∀ (xc : OtherUsers 1 0 → Bool) (b : Bool),
      paperGBar π 1 A hA 0 xc b = 1 ∧ paperGUnder π 1 A hA 0 xc b = 1 := by
    intro xc b
    have hWit : ∃ (zc : OtherUsers 1 0 → Bool) (z₀ : Bool),
        0 < jointAgedProb π 1 A hA ((splitUserEquiv 0).symm (b, xc))
              ((splitUserEquiv 0).symm (z₀, zc)) := by
      refine ⟨default, false, ?_⟩
      rw [hJoint]
      simp only [splitUserEquiv_symm_apply_self, Bool.false_eq_true, ↓reduceIte]
      cases b
      · simp
      · simp; linarith
    have hVal : ∀ (zc : OtherUsers 1 0 → Bool) (z₀ : Bool),
        0 < jointAgedProb π 1 A hA ((splitUserEquiv 0).symm (b, xc))
              ((splitUserEquiv 0).symm (z₀, zc)) →
          paperGProd π 1 A hA 0 xc b zc z₀ = 1 := by
      intro zc z₀ hz
      rw [hJoint] at hz
      simp only [splitUserEquiv_symm_apply_self] at hz
      have hpos_i : 0 < probX_iZ_i π 1 A hA 0 b z₀ := by
        rw [hProbXiZi]; exact hz
      simp only [paperGProd_apply, ratioR1_apply, condX_iGivenX_complZ_compl_apply,
        condX_iGivenX_compl_apply, ratioR2_apply, condX_complGivenX_iZ_i_apply,
        condX_complGivenX_i_apply, probX_tZ_compl_apply, probX_tZ_i_apply,
        Equiv.apply_symm_apply, hProbXcZc, hProbXc, hMarg, hProbXi, splitUserEquiv_symm_apply_self]
      have h1 : (∑ z_i : Bool,
          jointAgedProb π 1 A hA ((splitUserEquiv 0).symm (b, xc))
            ((splitUserEquiv 0).symm (z_i, zc))) = 1 / 2 := by
        rw [Fintype.sum_bool]
        simp only [hJoint, splitUserEquiv_symm_apply_self]
        cases b <;> norm_num; ring
      have h2 : (∑ z_c : OtherUsers 1 0 → Bool,
          jointAgedProb π 1 A hA ((splitUserEquiv 0).symm (b, xc))
            ((splitUserEquiv 0).symm (z₀, z_c))) = probX_iZ_i π 1 A hA 0 b z₀ := by
        rw [Finset.sum_eq_single zc (fun w _ hw ↦ absurd (Subsingleton.elim w zc) hw) (by simp),
          hJoint, hProbXiZi]
        simp [splitUserEquiv_symm_apply_self]
      rw [h1, h2, div_self hpos_i.ne']
      norm_num
    exact ⟨paperGBar_eq_const_of_support _ _ _ _ _ _ _ 1 hWit hVal,
      paperGUnder_eq_const_of_support _ _ _ _ _ _ _ 1 hWit hVal⟩
  have hCondZi : ∀ b z₀ : Bool,
      condZ_iGivenX_i π 1 A hA 0 b z₀ =
        if b then (if z₀ then δ else 1 - δ) else (if z₀ then 0 else 1) := by
    intro b z₀
    rw [condZ_iGivenX_i_apply, hProbXiZi, hProbXi]
    cases b <;> cases z₀ <;> simp
  have hCorr : paperBoundedAgedCorr {π} 1 A hA = δ := by
    rw [paperBoundedAgedCorr_apply]
    have hsub : (1 - δ) - 1 = -δ := by ring
    have hsub2 : 1 - (1 - δ) = δ := by ring
    refine le_antisymm (Real.sSup_le ?_ hδ₀.le) ?_
    · rintro r ⟨π', hπ', i, xc, b, b', _, _, rfl⟩
      rw [Set.mem_singleton_iff] at hπ'; subst hπ'
      obtain rfl : i = 0 := Fin.eq_zero i
      cases b <;> cases b' <;>
        simp only [(hG xc _).1, (hG xc _).2, one_mul, Fintype.sum_bool,
          hCondZi, ↓reduceIte, Bool.false_eq_true, sub_zero, sub_self, zero_sub, hsub, hsub2,
          abs_zero, abs_neg, abs_of_pos hδ₀] <;>
        linarith
    · refine le_csSup ⟨1, by
        rintro r ⟨π', hπ', i, xc, b, b', _, _, rfl⟩
        rw [Set.mem_singleton_iff] at hπ'; subst hπ'
        obtain rfl : i = 0 := Fin.eq_zero i
        cases b <;> cases b' <;>
          simp only [(hG xc _).1, (hG xc _).2, one_mul, Fintype.sum_bool,
            hCondZi, ↓reduceIte, Bool.false_eq_true, sub_zero, sub_self, zero_sub, hsub, hsub2,
            abs_zero, abs_neg, abs_of_pos hδ₀] <;>
          linarith⟩
        ⟨π, rfl, 0, default, true, false, ?_, ?_, ?_⟩
      · rw [hMarg]; norm_num
      · rw [hMarg]; norm_num
      · simp only [(hG default true).1, (hG default false).2, one_mul, Fintype.sum_bool,
          hCondZi true true, hCondZi false true, hCondZi true false, hCondZi false false,
          ↓reduceIte, Bool.false_eq_true, sub_zero, abs_of_pos hδ₀, hsub, abs_neg]
        ring
  refine ⟨hs1, hCorr, ?_, ?_⟩
  · rw [hCorr]
    exact PaperLib.InformationTheory.mul_lt_log_one_add_mul_exp_sub_one hδ₀ hδ₁ hε.ne'
  · rw [hCorr]
    have hx_t : sliceMarginal π 1 x_t ≠ 0 := by
      intro h0; have h := hMarg x_t; rw [sliceMarginalReal_apply, h0, ENNReal.toReal_zero] at h
      norm_num at h
    have hx_f : sliceMarginal π 1 x_f ≠ 0 := by
      intro h0; have h := hMarg x_f; rw [sliceMarginalReal_apply, h0, ENNReal.toReal_zero] at h
      norm_num at h
    have hHam : HammingDistOne x_t x_f :=
      (hammingDistOne_iff _ _).mpr ⟨0, by simp [x_t, x_f], fun i hi ↦ absurd (Fin.eq_zero i) hi⟩
    let E : Set (Fin 1 → ℝ) := Set.univ.pi fun _ ↦ Set.Ioi (1 : ℝ)
    have hEm : MeasurableSet E := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi (a := (1 : ℝ))
    have hb : 0 < (1 : ℝ) / ε_C := one_div_pos.mpr hε
    have hAged_f : condAgedPMF π 1 A hA x_f hx_f = PMF.pure x_f := by
      ext z
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        condAgedPMF_def, condAgedMap_toReal_eq, hJoint, hMarg, PMF.pure_apply]
      by_cases hz : z = x_f
      · subst hz; simp [x_f]
      · have hz0 : z 0 = true := by
          cases h : z 0
          · exfalso; apply hz; ext j; fin_cases j; exact h
          · rfl
        simp [x_f, hz, hz0]
    have hOut_f :
        (condMechanismOutput π (franMechanism (sumQuery 1) 1 ε_C 1 A hA) 1 x_f hx_f).real E =
          Real.exp (-ε_C) / 2 := by
      rw [condMechanismOutput_fran_pure_Ioi π (sumQuery 1) zero_lt_one hε 1 A hA x_f hx_f x_f
        hAged_f (by simp [sumQuery_apply, x_f])]
      congr 1; simp [sumQuery_apply, x_f]
    have hOut_t :
        (condMechanismOutput π (franMechanism (sumQuery 1) 1 ε_C 1 A hA) 1 x_t hx_t).real E =
          δ * (1 / 2) + (1 - δ) * (Real.exp (-ε_C) / 2) := by
      rw [franMechanism_condOutput_eq_condAgedPMF, measureReal_def,
        Measure.bind_apply hEm (measurable_of_countable _).aemeasurable, lintegral_fintype]
      have hsum : (∑ z : Fin 1 → Bool,
          laplaceMechanism (sumQuery 1) 1 ε_C z E *
            (condAgedPMF π 1 A hA x_t hx_t).toMeasure {z}) =
          ENNReal.ofReal (δ * (1 / 2) + (1 - δ) * (Real.exp (-ε_C) / 2)) := by
        have hterm : ∀ z : Fin 1 → Bool,
            laplaceMechanism (sumQuery 1) 1 ε_C z E *
              (condAgedPMF π 1 A hA x_t hx_t).toMeasure {z} =
              ENNReal.ofReal ((((condDatabasePMF π 1 x_t hx_t).map
                (franAgedSnapshot 1 A hA) z).toReal) *
                (laplaceMechanism (sumQuery 1) 1 ε_C z).real E) := fun z ↦ by
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), condAgedPMF_def,
            measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
            ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]
        simp_rw [hterm, condAgedMap_toReal_eq, hJoint, hMarg]
        trans ∑ b : Bool,
            ENNReal.ofReal
              (((if x_t 0 then (if b then δ / 2 else (1 - δ) / 2) else (if b then 0 else 1 / 2)) /
                (1 / 2)) *
                (laplaceMechanism (sumQuery 1) 1 ε_C (fin1BoolEquiv.symm b)).real E)
        · exact Fintype.sum_equiv fin1BoolEquiv _ _
            (fun z ↦ by rw [fin1BoolEquiv.symm_apply_apply]; rfl)
        rw [Fintype.sum_bool]
        have hxt_lap : (laplaceMechanism (sumQuery 1) 1 ε_C x_t).real E = 1 / 2 := by
          rw [laplaceMechanism_apply]
          have hf1 : sumQuery 1 x_t = fun _ : Fin 1 ↦ (1 : ℝ) := by
            ext j; fin_cases j; simp [sumQuery_apply, x_t]
          rw [hf1, laplacePiMeasure_fin1_Ioi hb (le_rfl : (1 : ℝ) ≤ 1)]
          simp
        have hxf_lap : (laplaceMechanism (sumQuery 1) 1 ε_C x_f).real E = Real.exp (-ε_C) / 2 := by
          rw [laplaceMechanism_apply]
          have hf0 : sumQuery 1 x_f = fun _ : Fin 1 ↦ (0 : ℝ) := by
            ext j; fin_cases j; simp [sumQuery_apply, x_f]
          rw [hf0, laplacePiMeasure_fin1_Ioi hb (by norm_num : (0 : ℝ) ≤ 1)]
          congr 1
          rw [zero_sub, div_div_eq_mul_div, neg_one_mul, div_one]
        have heq_t : fin1BoolEquiv.symm true = x_t := rfl
        have heq_f : fin1BoolEquiv.symm false = x_f := rfl
        rw [heq_t, heq_f, hxt_lap, hxf_lap]
        simp only [x_t, ↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      rw [hsum, ENNReal.toReal_ofReal (by positivity)]
    refine not_isCSDPAt_of_measureReal_gt 1 _ (δ * ε_C) π hHam hx_t hx_f hEm ?_
    rw [hOut_t, hOut_f]
    have hlt := Real.exp_lt_exp.mpr
      (PaperLib.InformationTheory.mul_lt_log_one_add_mul_exp_sub_one hδ₀ hδ₁ hε.ne')
    rw [Real.exp_log (by nlinarith [Real.exp_pos ε_C])] at hlt
    have hexp : Real.exp ε_C * Real.exp (-ε_C) = 1 := by
      rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos ε_C).ne']
    have hpos_e : 0 < Real.exp (-ε_C) := Real.exp_pos _
    have h1 : Real.exp (δ * ε_C) * (Real.exp (-ε_C) / 2) <
        (1 + δ * (Real.exp ε_C - 1)) * (Real.exp (-ε_C) / 2) :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    have h2 : (1 + δ * (Real.exp ε_C - 1)) * (Real.exp (-ε_C) / 2) =
        δ * (1 / 2) + (1 - δ) * (Real.exp (-ε_C) / 2) := by
      calc
        (1 + δ * (Real.exp ε_C - 1)) * (Real.exp (-ε_C) / 2)
            = δ * ((Real.exp ε_C * Real.exp (-ε_C)) / 2) +
                (1 - δ) * (Real.exp (-ε_C) / 2) := by ring
        _ = δ * (1 / 2) + (1 - δ) * (Real.exp (-ε_C) / 2) := by rw [hexp]
    linarith

private def slice01Fin3Equiv : (Fin 2 → Fin 3 → Bool) ≃ (Fin 3 → Bool) × (Fin 3 → Bool) where
  toFun X := (X 1, X 0)
  invFun p u := if u = 0 then p.2 else p.1
  left_inv X := by ext u i; fin_cases u <;> rfl
  right_inv _ := by ext <;> rfl

/-- Shared-clone counterexample distribution on $T = 2, s = 3$ binary databases where
$X_0^{(0)} = X_0^{(1)} = X_0^{(2)} = X_1^{(0)}$ with uniform independent bits
$(X_1^{(0)}, X_1^{(1)}, X_1^{(2)})$ (each realization in the support has weight $8^{-1}$). -/
noncomputable def sharedClone3PMF : PMF (Fin 2 → Fin 3 → Bool) :=
  PMF.ofFintype
    (fun X ↦ if X 0 = (fun _ ↦ X 1 0) then 8⁻¹ else 0)
    (by
      trans ∑ p : (Fin 3 → Bool) × (Fin 3 → Bool),
          if p.2 = (fun _ ↦ p.1 0) then (8⁻¹ : ℝ≥0∞) else 0
      · exact Fintype.sum_equiv slice01Fin3Equiv _ _ (fun _ ↦ rfl)
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_num
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

private lemma sharedClone3_jointAgedProb_eq (A : Fin 3 → ℕ)
    (hA : ∀ j : Fin 3, A j ≤ (1 : Fin 2).1) (hA0 : A 0 = 1) (hA1 : A 1 = 1) (hA2 : A 2 = 1)
    (u z : Fin 3 → Bool) :
    jointAgedProb sharedClone3PMF 1 A hA u z =
      if z = (fun _ ↦ u 0) then (1 / 8 : ℝ) else 0 := by
  rw [jointAgedProb_eq_sum]
  let X₀ : Fin 2 → Fin 3 → Bool := slice01Fin3Equiv.symm (u, z)
  have hi0 : franAgedIndex 1 A hA 0 = 0 := Fin.ext (by simp [franAgedIndex_val, hA0])
  have hi1 : franAgedIndex 1 A hA 1 = 0 := Fin.ext (by simp [franAgedIndex_val, hA1])
  have hi2 : franAgedIndex 1 A hA 2 = 0 := Fin.ext (by simp [franAgedIndex_val, hA2])
  have h1 : X₀ 1 = u := rfl
  have h2 : franAgedSnapshot 1 A hA X₀ = z := by
    ext i; fin_cases i <;> simp [franAgedSnapshot_apply, hi0, hi1, hi2, X₀, slice01Fin3Equiv]
  have hEq0 : (u, z) = (X₀ 1, franAgedSnapshot 1 A hA X₀) := Prod.ext h1.symm h2.symm
  have hsingle : (∑ X : Fin 2 → Fin 3 → Bool,
      if (u, z) = (X 1, franAgedSnapshot 1 A hA X) then (sharedClone3PMF X).toReal else 0) =
      (sharedClone3PMF X₀).toReal := by
    refine (Finset.sum_eq_single
      (f := fun X : Fin 2 → Fin 3 → Bool ↦
        if (u, z) = (X 1, franAgedSnapshot 1 A hA X) then (sharedClone3PMF X).toReal else 0)
      X₀ (fun Y _ hY ↦ ?_) (fun h ↦ absurd (Finset.mem_univ X₀) h)).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd hEq0 h)
    split_ifs with hEq
    · exfalso; apply hY
      have h1' := (Prod.ext_iff.mp hEq).1
      have h2' := (Prod.ext_iff.mp hEq).2
      ext s' i; fin_cases s'
      · fin_cases i
        · simpa [franAgedSnapshot_apply, hi0, X₀, slice01Fin3Equiv] using (congrFun h2' 0).symm
        · simpa [franAgedSnapshot_apply, hi1, X₀, slice01Fin3Equiv] using (congrFun h2' 1).symm
        · simpa [franAgedSnapshot_apply, hi2, X₀, slice01Fin3Equiv] using (congrFun h2' 2).symm
      · exact (congrFun h1' i).symm
    · rfl
  rw [hsingle]
  have hval : sharedClone3PMF X₀ = if z = (fun _ ↦ u 0) then 8⁻¹ else 0 := rfl
  rw [hval]
  split_ifs <;> norm_num

private lemma sharedClone3_sliceMarginalReal_eq (u : Fin 3 → Bool) :
    sliceMarginalReal sharedClone3PMF 1 u = 1 / 8 := by
  let A : Fin 3 → ℕ := fun _ ↦ 1
  have hA : ∀ j : Fin 3, A j ≤ (1 : Fin 2).1 := fun _ ↦ le_rfl
  rw [← sum_jointAgedProb_eq_sliceMarginalReal sharedClone3PMF 1 A hA u]
  simp_rw [sharedClone3_jointAgedProb_eq A hA rfl rfl rfl]
  simp

private lemma sharedClone3_probX_i_eq (i : Fin 3) (x_i : Bool) :
    probX_i sharedClone3PMF 1 i x_i = 1 / 2 := by
  rw [probX_i_apply]
  simp_rw [sharedClone3_sliceMarginalReal_eq]
  have hcard : Fintype.card (OtherUsers 3 i → Bool) = 4 := by
    fin_cases i <;> decide
  simp [hcard]
  norm_num

private lemma sharedClone3_probX_compl_eq (i : Fin 3) (x_c : OtherUsers 3 i → Bool) :
    probX_compl sharedClone3PMF 1 i x_c = 1 / 4 := by
  rw [probX_compl_apply]
  simp_rw [sharedClone3_sliceMarginalReal_eq, Fintype.sum_bool]
  norm_num

private lemma splitUserEquiv_symm_eq_const_iff {𝒳 : Type*} {s : ℕ} (i : Fin s)
    (z_i b : 𝒳) (z_c : OtherUsers s i → 𝒳) :
    (splitUserEquiv i).symm (z_i, z_c) = (fun _ ↦ b) ↔
      z_i = b ∧ z_c = (fun _ ↦ b) := by
  rw [(splitUserEquiv i).symm_apply_eq]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨h1, h2⟩
    ext
    · exact h1
    · exact congrFun h2 _

private lemma sharedClone3_probX_tZ_i_eq (A : Fin 3 → ℕ)
    (hA : ∀ j : Fin 3, A j ≤ (1 : Fin 2).1) (hA0 : A 0 = 1) (hA1 : A 1 = 1) (hA2 : A 2 = 1)
    (i : Fin 3) (x_t : Fin 3 → Bool) (z_i : Bool) :
    probX_tZ_i sharedClone3PMF 1 A hA i x_t z_i =
      if z_i = x_t 0 then (1 / 8 : ℝ) else 0 := by
  rw [probX_tZ_i_apply]
  simp_rw [sharedClone3_jointAgedProb_eq A hA hA0 hA1 hA2, splitUserEquiv_symm_eq_const_iff]
  by_cases hz : z_i = x_t 0
  · simp [hz]
  · simp [hz]

private lemma sharedClone3_probX_tZ_compl_eq (A : Fin 3 → ℕ)
    (hA : ∀ j : Fin 3, A j ≤ (1 : Fin 2).1) (hA0 : A 0 = 1) (hA1 : A 1 = 1) (hA2 : A 2 = 1)
    (i : Fin 3) (x_t : Fin 3 → Bool) (z_c : OtherUsers 3 i → Bool) :
    probX_tZ_compl sharedClone3PMF 1 A hA i x_t z_c =
      if z_c = (fun _ ↦ x_t 0) then (1 / 8 : ℝ) else 0 := by
  rw [probX_tZ_compl_apply]
  simp_rw [sharedClone3_jointAgedProb_eq A hA hA0 hA1 hA2, splitUserEquiv_symm_eq_const_iff]
  by_cases hz : z_c = (fun _ ↦ x_t 0)
  · simp [hz]
  · simp [hz]

private lemma sharedClone3_probX_iZ_i_zero (A : Fin 3 → ℕ)
    (hA : ∀ j : Fin 3, A j ≤ (1 : Fin 2).1) (hA0 : A 0 = 1) (hA1 : A 1 = 1) (hA2 : A 2 = 1)
    (x₀ z₀ : Bool) :
    probX_iZ_i sharedClone3PMF 1 A hA 0 x₀ z₀ = if z₀ = x₀ then (1 / 2 : ℝ) else 0 := by
  rw [probX_iZ_i_apply]
  simp_rw [sharedClone3_probX_tZ_i_eq A hA hA0 hA1 hA2, splitUserEquiv_symm_apply_self]
  have hcard : Fintype.card (OtherUsers 3 0 → Bool) = 4 := by decide
  by_cases hz : z₀ = x₀
  · simp [hz, hcard]; norm_num
  · simp [hz]

private lemma sharedClone3_probX_complZ_compl_zero_const (A : Fin 3 → ℕ)
    (hA : ∀ j : Fin 3, A j ≤ (1 : Fin 2).1) (hA0 : A 0 = 1) (hA1 : A 1 = 1) (hA2 : A 2 = 1)
    (x_c : OtherUsers 3 0 → Bool) (b : Bool) :
    probX_complZ_compl sharedClone3PMF 1 A hA 0 x_c (fun _ ↦ b) = 1 / 8 := by
  rw [probX_complZ_compl_apply]
  simp_rw [sharedClone3_probX_tZ_compl_eq A hA hA0 hA1 hA2, splitUserEquiv_symm_apply_self,
    Fintype.sum_bool]
  have hne : (fun _ : OtherUsers 3 0 ↦ b) ≠ (fun _ ↦ !b) := fun h ↦ by
    have h1 := congrFun h ⟨1, by decide⟩
    cases b <;> simp at h1
  cases b <;> simp only [Bool.not_false, Bool.not_true] at hne <;> simp [hne]

private lemma sum_otherUsers3_eval {i : Fin 3} (hi : i ≠ 0) (b : Bool) :
    (∑ x_c : OtherUsers 3 i → Bool,
      if b = x_c (OtherUsers.mk 0 hi.symm) then (1 / 8 : ℝ) else 0) = 1 / 4 := by
  fin_cases i
  · exact absurd rfl hi
  · let e : (OtherUsers 3 1 → Bool) ≃ Bool × Bool :=
      ⟨fun f ↦ (f ⟨0, by decide⟩, f ⟨2, by decide⟩),
       fun p j ↦ if j.1 = 0 then p.1 else p.2,
       fun f ↦ by
         ext ⟨k, hk⟩; fin_cases k
         · rfl
         · exact absurd rfl hk
         · rfl,
       fun _ ↦ by ext <;> rfl⟩
    refine (Fintype.sum_equiv e _
      (fun p ↦ if b = p.1 then (1 / 8 : ℝ) else 0) fun _ ↦ rfl).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    cases b <;> norm_num
  · let e : (OtherUsers 3 2 → Bool) ≃ Bool × Bool :=
      ⟨fun f ↦ (f ⟨0, by decide⟩, f ⟨1, by decide⟩),
       fun p j ↦ if j.1 = 0 then p.1 else p.2,
       fun f ↦ by
         ext ⟨k, hk⟩; fin_cases k
         · rfl
         · rfl
         · exact absurd rfl hk,
       fun _ ↦ by ext <;> rfl⟩
    refine (Fintype.sum_equiv e _
      (fun p ↦ if b = p.1 then (1 / 8 : ℝ) else 0) fun _ ↦ rfl).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    cases b <;> norm_num

private lemma sharedClone3_probX_iZ_i_ne_zero (A : Fin 3 → ℕ)
    (hA : ∀ j : Fin 3, A j ≤ (1 : Fin 2).1) (hA0 : A 0 = 1) (hA1 : A 1 = 1) (hA2 : A 2 = 1)
    {i : Fin 3} (hi : i ≠ 0) (x_i z_i : Bool) :
    probX_iZ_i sharedClone3PMF 1 A hA i x_i z_i = 1 / 4 := by
  rw [probX_iZ_i_apply]
  simp_rw [sharedClone3_probX_tZ_i_eq A hA hA0 hA1 hA2,
    splitUserEquiv_symm_apply_ne i x_i _ hi.symm]
  exact sum_otherUsers3_eval hi z_i

private lemma sharedClone3_probX_complZ_compl_ne_zero (A : Fin 3 → ℕ)
    (hA : ∀ j : Fin 3, A j ≤ (1 : Fin 2).1) (hA0 : A 0 = 1) (hA1 : A 1 = 1) (hA2 : A 2 = 1)
    {i : Fin 3} (hi : i ≠ 0) (x_c z_c : OtherUsers 3 i → Bool) :
    probX_complZ_compl sharedClone3PMF 1 A hA i x_c z_c =
      if z_c = (fun _ ↦ x_c (OtherUsers.mk 0 hi.symm)) then (1 / 4 : ℝ) else 0 := by
  rw [probX_complZ_compl_apply]
  simp_rw [sharedClone3_probX_tZ_compl_eq A hA hA0 hA1 hA2,
    splitUserEquiv_symm_apply_ne i _ x_c hi.symm, Fintype.sum_bool]
  split_ifs <;> norm_num

private lemma sharedClone3_ratioR1_R2_eq (A : Fin 3 → ℕ)
    (hA : ∀ j : Fin 3, A j ≤ (1 : Fin 2).1) (hA0 : A 0 = 1) (hA1 : A 1 = 1) (hA2 : A 2 = 1)
    (i : Fin 3) (x_c : OtherUsers 3 i → Bool) (x_i : Bool) (z_c : OtherUsers 3 i → Bool)
    (z_i : Bool)
    (hz : 0 < jointAgedProb sharedClone3PMF 1 A hA
      ((splitUserEquiv i).symm (x_i, x_c)) ((splitUserEquiv i).symm (z_i, z_c))) :
    let x_t := (splitUserEquiv i).symm (x_i, x_c)
    let z := (splitUserEquiv i).symm (z_i, z_c)
    (i = 0 → ratioR1 sharedClone3PMF 1 A hA i x_t z = 2 ∧
      ratioR2 sharedClone3PMF 1 A hA i x_t z = 1) ∧
    (i ≠ 0 → ratioR1 sharedClone3PMF 1 A hA i x_t z = 1 ∧
      ratioR2 sharedClone3PMF 1 A hA i x_t z = 2) := by
  intro x_t z
  rw [sharedClone3_jointAgedProb_eq A hA hA0 hA1 hA2] at hz
  have hzeq : z = fun _ ↦ x_t 0 := by
    split_ifs at hz with h
    · exact h
    · norm_num at hz
  have hsplit : z_i = x_t 0 ∧ z_c = (fun _ ↦ x_t 0) :=
    (splitUserEquiv_symm_eq_const_iff i z_i (x_t 0) z_c).mp hzeq
  constructor
  · intro hi0
    subst hi0
    have hx0 : x_t 0 = x_i := splitUserEquiv_symm_apply_self 0 x_i x_c
    rw [hx0] at hsplit
    simp only [ratioR1_apply, condX_iGivenX_complZ_compl_apply, condX_iGivenX_compl_apply,
      ratioR2_apply, condX_complGivenX_iZ_i_apply, condX_complGivenX_i_apply,
      x_t, z, Equiv.apply_symm_apply,
      sharedClone3_probX_tZ_compl_eq A hA hA0 hA1 hA2,
      sharedClone3_probX_tZ_i_eq A hA hA0 hA1 hA2,
      sharedClone3_sliceMarginalReal_eq, sharedClone3_probX_compl_eq, sharedClone3_probX_i_eq,
      hx0, hsplit.1, hsplit.2, ↓reduceIte,
      sharedClone3_probX_complZ_compl_zero_const A hA hA0 hA1 hA2,
      sharedClone3_probX_iZ_i_zero A hA hA0 hA1 hA2]
    norm_num
  · intro hi0
    have hx0 : ((splitUserEquiv i).symm (x_i, x_c)) 0 = x_c (OtherUsers.mk 0 hi0.symm) :=
      splitUserEquiv_symm_apply_ne i x_i x_c hi0.symm
    have hx0' : x_t 0 = x_c (OtherUsers.mk 0 hi0.symm) := hx0
    rw [hx0'] at hsplit
    simp only [ratioR1_apply, condX_iGivenX_complZ_compl_apply, condX_iGivenX_compl_apply,
      ratioR2_apply, condX_complGivenX_iZ_i_apply, condX_complGivenX_i_apply,
      x_t, z, Equiv.apply_symm_apply, splitUserEquiv_symm_apply_self,
      sharedClone3_probX_tZ_compl_eq A hA hA0 hA1 hA2,
      sharedClone3_probX_tZ_i_eq A hA hA0 hA1 hA2,
      sharedClone3_sliceMarginalReal_eq, sharedClone3_probX_compl_eq, sharedClone3_probX_i_eq,
      hsplit.1, hsplit.2,
      sharedClone3_probX_complZ_compl_ne_zero A hA hA0 hA1 hA2 hi0,
      sharedClone3_probX_iZ_i_ne_zero A hA hA0 hA1 hA2 hi0]
    rw [hx0]
    simp only [↓reduceIte]
    norm_num

private lemma sharedClone3_condZ_iGivenX_i_eq (A : Fin 3 → ℕ)
    (hA : ∀ j : Fin 3, A j ≤ (1 : Fin 2).1) (hA0 : A 0 = 1) (hA1 : A 1 = 1) (hA2 : A 2 = 1)
    (i : Fin 3) (x_i z_i : Bool) :
    condZ_iGivenX_i sharedClone3PMF 1 A hA i x_i z_i =
      if i = 0 then (if z_i = x_i then 1 else 0) else 1 / 2 := by
  rw [condZ_iGivenX_i_apply, sharedClone3_probX_i_eq]
  by_cases hi : i = 0
  · subst hi
    rw [sharedClone3_probX_iZ_i_zero A hA hA0 hA1 hA2]
    simp only [↓reduceIte]
    split_ifs <;> norm_num
  · rw [sharedClone3_probX_iZ_i_ne_zero A hA hA0 hA1 hA2 hi]
    simp only [hi, ↓reduceIte]
    norm_num

private lemma sharedClone3_paperBoundedAgedCorr_eq_two :
    let A : Fin 3 → ℕ := fun _ ↦ 1
    let hA : ∀ j : Fin 3, A j ≤ (1 : Fin 2).1 := fun _ ↦ le_rfl
    paperBoundedAgedCorr {sharedClone3PMF} 1 A hA = 2 := by
  intro A hA
  have hG : ∀ (i : Fin 3) (x_c : OtherUsers 3 i → Bool) (x_i : Bool),
      paperGBar sharedClone3PMF 1 A hA i x_c x_i = 2 ∧
        paperGUnder sharedClone3PMF 1 A hA i x_c x_i = 2 := by
    intro i x_c x_i
    have hWit : ∃ (z_c : OtherUsers 3 i → Bool) (z_i : Bool),
        0 < jointAgedProb sharedClone3PMF 1 A hA ((splitUserEquiv i).symm (x_i, x_c))
              ((splitUserEquiv i).symm (z_i, z_c)) := by
      let b := ((splitUserEquiv i).symm (x_i, x_c)) 0
      refine ⟨fun _ ↦ b, b, ?_⟩
      rw [sharedClone3_jointAgedProb_eq A hA rfl rfl rfl]
      have hconst : (splitUserEquiv i).symm (b, fun _ : OtherUsers 3 i ↦ b) = fun _ ↦ b :=
        (splitUserEquiv_symm_eq_const_iff i b b (fun _ ↦ b)).mpr ⟨rfl, rfl⟩
      simp only [hconst, b, ↓reduceIte]
      norm_num
    have hVal : ∀ (z_c : OtherUsers 3 i → Bool) (z_i : Bool),
        0 < jointAgedProb sharedClone3PMF 1 A hA ((splitUserEquiv i).symm (x_i, x_c))
              ((splitUserEquiv i).symm (z_i, z_c)) →
          paperGProd sharedClone3PMF 1 A hA i x_c x_i z_c z_i = 2 := by
      intro z_c z_i hz
      have hr := sharedClone3_ratioR1_R2_eq A hA rfl rfl rfl i x_c x_i z_c z_i hz
      rw [paperGProd_apply]
      by_cases hi : i = 0
      · obtain ⟨hr1, hr2⟩ := hr.1 hi
        rw [hr1, hr2]; norm_num
      · obtain ⟨hr1, hr2⟩ := hr.2 hi
        rw [hr1, hr2]; norm_num
    exact ⟨paperGBar_eq_const_of_support _ _ _ _ _ _ _ 2 hWit hVal,
      paperGUnder_eq_const_of_support _ _ _ _ _ _ _ 2 hWit hVal⟩
  have hTerm : ∀ (i : Fin 3) (x_c : OtherUsers 3 i → Bool) (x_i x'_i : Bool),
      (1 / 2 : ℝ) * ∑ z_i : Bool,
        |paperGBar sharedClone3PMF 1 A hA i x_c x_i *
            condZ_iGivenX_i sharedClone3PMF 1 A hA i x_i z_i -
          paperGUnder sharedClone3PMF 1 A hA i x_c x'_i *
            condZ_iGivenX_i sharedClone3PMF 1 A hA i x'_i z_i| =
        if i = 0 ∧ x_i ≠ x'_i then 2 else 0 := by
    intro i x_c x_i x'_i
    rw [(hG i x_c x_i).1, (hG i x_c x'_i).2]
    simp_rw [sharedClone3_condZ_iGivenX_i_eq A hA rfl rfl rfl, Fintype.sum_bool]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      cases x_i <;> cases x'_i <;> norm_num
    · simp only [hi, ↓reduceIte, false_and]
      norm_num
  rw [paperBoundedAgedCorr_apply]
  refine le_antisymm (Real.sSup_le ?_ (by norm_num)) ?_
  · rintro r ⟨π, hπ, i, x_c, x_i, x'_i, _, _, rfl⟩
    rw [Set.mem_singleton_iff] at hπ; subst hπ
    rw [hTerm]
    split_ifs <;> norm_num
  · let x_c : OtherUsers 3 0 → Bool := fun _ ↦ false
    refine le_csSup ⟨2, by
      rintro r ⟨π, hπ, i, x_c', x_i', x''_i, _, _, rfl⟩
      rw [Set.mem_singleton_iff] at hπ; subst hπ
      rw [hTerm]
      split_ifs <;> norm_num⟩
      ⟨sharedClone3PMF, rfl, 0, x_c, true, false, ?_, ?_, ?_⟩
    · rw [sharedClone3_sliceMarginalReal_eq]; norm_num
    · rw [sharedClone3_sliceMarginalReal_eq]; norm_num
    · rw [hTerm]; norm_num

/-- **Counterexample 3 to literal Theorem 2 (`thm:tight` and Appendix C,
`Yifan_CONF_v15.tex:1276, 1290`)**:
On $s = 3$ binary users (`sharedClone3PMF`) at $t = 1$ with AoI $A = (1, 1, 1)$,
$Z_0 = Z_1 = Z_2 = X_1^{(0)}$, and query `sumQuery 3` ($f(z) = z_0 + z_1 + z_2$, $\Delta_f = 1$),
every positive-probability realization has $R_1 R_2 = 2$ ($R_1 = 2, R_2 = 1$ at $i = 0$ with
$\Pr[z_0 \mid x_0] = \mathbf{1}[z_0 = x_0]$ giving TV contribution $2$; $R_1 = 1, R_2 = 2$ at
$i \in \{1, 2\}$ with $\Pr[z_i \mid x_i] = 1/2$ giving TV contribution $0$), so
`paperBoundedAgedCorr {sharedClone3PMF} 1 A hA = 2`. Yet Appendix C (`Yifan_CONF_v15.tex:1276,
1290`) drops $(f(\overline{z}) - f(\underline{z}))/\Delta_f$ and ignores multi-coordinate variation
of $z_{-i}$: changing $X_1^{(0)}$ shifts `sumQuery 3` by $3 = 3\Delta_f$, so FRAN has leakage
$3\varepsilon_C > 2\varepsilon_C$ and violates
`(paperBoundedAgedCorr {sharedClone3PMF} 1 A hA * ε_C)`-CSDP for every $\varepsilon_C > 0$. -/
theorem theorem2_unscaled_sensitivity_counterexample {ε_C : ℝ} (hε : 0 < ε_C) :
    let A : Fin 3 → ℕ := fun _ ↦ 1
    let hA : ∀ j : Fin 3, A j ≤ (1 : Fin 2).1 := fun _ ↦ le_rfl
    exactSliceSensitivity 1 (sumQuery 3) = 1 ∧
      paperBoundedAgedCorr {sharedClone3PMF} 1 A hA = 2 ∧
      ¬ IsCSDPAt 1 (franMechanism (sumQuery 3) 1 ε_C 1 A hA)
        (paperBoundedAgedCorr {sharedClone3PMF} 1 A hA * ε_C) {sharedClone3PMF} := by
  intro A hA
  have hs1 : exactSliceSensitivity 1 (sumQuery 3) = 1 := by
    simpa using sumQuery_exactSliceSensitivity (s := 3) (k := 1) (by decide)
  have hCorr : paperBoundedAgedCorr {sharedClone3PMF} 1 A hA = 2 :=
    sharedClone3_paperBoundedAgedCorr_eq_two
  refine ⟨hs1, hCorr, ?_⟩
  rw [hCorr]
  let x_t : Fin 3 → Bool := fun i ↦ if i = 0 then true else false
  let x_f : Fin 3 → Bool := fun _ ↦ false
  have hx_t : sliceMarginal sharedClone3PMF 1 x_t ≠ 0 := by
    intro h0
    have h := sharedClone3_sliceMarginalReal_eq x_t
    rw [sliceMarginalReal_apply, h0, ENNReal.toReal_zero] at h
    norm_num at h
  have hx_f : sliceMarginal sharedClone3PMF 1 x_f ≠ 0 := by
    intro h0
    have h := sharedClone3_sliceMarginalReal_eq x_f
    rw [sliceMarginalReal_apply, h0, ENNReal.toReal_zero] at h
    norm_num at h
  have hHam : HammingDistOne x_t x_f :=
    (hammingDistOne_iff _ _).mpr ⟨0, by simp [x_t, x_f], fun i hi ↦ by simp [x_t, x_f, hi]⟩
  have hAged_t : condAgedPMF sharedClone3PMF 1 A hA x_t hx_t = PMF.pure (fun _ ↦ true) := by
    ext z
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      condAgedPMF_def, condAgedMap_toReal_eq,
      sharedClone3_jointAgedProb_eq A hA rfl rfl rfl,
      sharedClone3_sliceMarginalReal_eq, PMF.pure_apply]
    have hx_t0 : x_t 0 = true := rfl
    rw [hx_t0]
    by_cases hz : z = fun _ ↦ true
    · subst hz; simp
    · simp [hz]
  have hAged_f : condAgedPMF sharedClone3PMF 1 A hA x_f hx_f = PMF.pure (fun _ ↦ false) := by
    ext z
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      condAgedPMF_def, condAgedMap_toReal_eq,
      sharedClone3_jointAgedProb_eq A hA rfl rfl rfl,
      sharedClone3_sliceMarginalReal_eq, PMF.pure_apply]
    have hx_f0 : x_f 0 = false := rfl
    rw [hx_f0]
    by_cases hz : z = fun _ ↦ false
    · subst hz; simp
    · simp [hz]
  let E : Set (Fin 1 → ℝ) := Set.univ.pi fun _ ↦ Set.Ioi (3 : ℝ)
  have hEm : MeasurableSet E := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi (a := (3 : ℝ))
  have hOut_t : (condMechanismOutput sharedClone3PMF
      (franMechanism (sumQuery 3) 1 ε_C 1 A hA) 1 x_t hx_t).real E = 1 / 2 := by
    rw [condMechanismOutput_fran_pure_Ioi sharedClone3PMF (sumQuery 3) zero_lt_one hε 1 A hA x_t
      hx_t (fun _ ↦ true) hAged_t (by simp [sumQuery_apply])]
    simp [sumQuery_apply]
  have hOut_f : (condMechanismOutput sharedClone3PMF
      (franMechanism (sumQuery 3) 1 ε_C 1 A hA) 1 x_f hx_f).real E =
      Real.exp (-3 * ε_C) / 2 := by
    rw [condMechanismOutput_fran_pure_Ioi sharedClone3PMF (sumQuery 3) zero_lt_one hε 1 A hA x_f
      hx_f (fun _ ↦ false) hAged_f (by simp [sumQuery_apply])]
    congr 1; simp [sumQuery_apply]
  refine not_isCSDPAt_of_measureReal_gt 1 _ (2 * ε_C) sharedClone3PMF hHam hx_t hx_f hEm ?_
  rw [hOut_t, hOut_f]
  have hexp : Real.exp (2 * ε_C) * Real.exp (-3 * ε_C) = Real.exp (-ε_C) := by
    rw [← Real.exp_add]; ring_nf
  have hlt1 : Real.exp (-ε_C) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hε)
  linarith [show Real.exp (2 * ε_C) * (Real.exp (-3 * ε_C) / 2) = Real.exp (-ε_C) / 2 by
    rw [← hexp]; ring]

end Counterexamples

end Papers.arxiv_2511_18025
