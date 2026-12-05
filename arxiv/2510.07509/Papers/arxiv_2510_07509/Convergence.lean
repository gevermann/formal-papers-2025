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

import Mathlib.Tactic

/-!
# Convergence of Multimodal Co-Training (`arXiv:2510.07509v1`)

Formalization of Section 3.2 (Lemma 3.4, Expected Improvement via Pseudo-Labeling) for two-view
binary multimodal co-training: pseudo-label pushforward and mixture distributions for both views,
Angluin–Laird / Blum–Mitchell mixture error identities under conditional independence and symmetric
class-conditional noise, finite-sample VC excess-risk bounds on the retraining mixtures, and
one-step expected error improvement. Iterative round-by-round geometric convergence (Theorem 3.5) is
formalized in `Papers.«arxiv-2510.07509».IterativeConvergence`.

## Main declarations

- `Papers.«arxiv-2510.07509».pseudoLabelMeasure`,
  `Papers.«arxiv-2510.07509».pseudoLabelMeasure_def`,
  `Papers.«arxiv-2510.07509».instIsProbabilityMeasurePseudoLabelMeasure`,
  `Papers.«arxiv-2510.07509».mixtureMeasure`,
  `Papers.«arxiv-2510.07509».mixtureMeasure_def`,
  `Papers.«arxiv-2510.07509».isProbabilityMeasure_mixtureMeasure`,
  `Papers.«arxiv-2510.07509».viewOneError_pseudoLabelMeasure_eq`,
  `Papers.«arxiv-2510.07509».viewOneError_mixtureMeasure_decomp`: second-view pseudo-label
  pushforward distribution $D_{\mathrm{pl}}$, retraining mixture
  $D_{\mathrm{mix}} = (1 - \alpha) P + \alpha D_{\mathrm{pl}}$, probability-measure instances,
  and view-1 error decompositions.
- `Papers.«arxiv-2510.07509».HasSymmetricCondErrorTwo`,
  `Papers.«arxiv-2510.07509».hasSymmetricCondErrorTwo_def`,
  `Papers.«arxiv-2510.07509».hasSymmetricCondErrorTwo_iff`,
  `Papers.«arxiv-2510.07509».disagreementRate_eq_of_areViewsCondIndep`,
  `Papers.«arxiv-2510.07509».viewOneError_mixtureMeasure_eq`: symmetric class-conditional error
  predicate $\eta_2$ for $h^{(2)}$, disagreement-rate identity
  $d(h^{(1)}, h^{(2)}) = \eta_2 + (1 - 2\eta_2) R_{0\text{–}1}(P, h^{(1)})$ under conditional
  independence, and exact view-1 mixture error identity.
- `Papers.«arxiv-2510.07509».expected_viewOneError_retrain_le`,
  `Papers.«arxiv-2510.07509».cotraining_one_step_expected_error_le`,
  `Papers.«arxiv-2510.07509».expected_error_convex_improvement_of_excess_risk`,
  `Papers.«arxiv-2510.07509».cotraining_one_step_expected_improvement`,
  `Papers.«arxiv-2510.07509».exists_alpha_cotraining_one_step_expected_improvement`,
  `Papers.«arxiv-2510.07509».exists_N_cotraining_one_step_expected_improvement`:
  finite-sample VC excess risk bound for empirical risk minimization on $N$ i.i.d. draws from a
  probability distribution $D$, Bayes-floor upper bound on the view-1 retraining mixture, convex
  excess-risk improvement helper, and repaired one-step expected error improvement (explicit
  $\alpha / 2$, existential $\alpha'$, and sufficiently-large-sample $N_0$ Lemma 3.4 forms).
- `Papers.«arxiv-2510.07509».viewTwoError_eq_of_hasSymmetricCondErrorTwo`,
  `Papers.«arxiv-2510.07509».pseudoLabelMeasureOne`,
  `Papers.«arxiv-2510.07509».pseudoLabelMeasureOne_def`,
  `Papers.«arxiv-2510.07509».instIsProbabilityMeasurePseudoLabelMeasureOne`,
  `Papers.«arxiv-2510.07509».mixtureMeasureOne`,
  `Papers.«arxiv-2510.07509».mixtureMeasureOne_def`,
  `Papers.«arxiv-2510.07509».isProbabilityMeasure_mixtureMeasureOne`,
  `Papers.«arxiv-2510.07509».HasSymmetricCondErrorOne`,
  `Papers.«arxiv-2510.07509».hasSymmetricCondErrorOne_def`,
  `Papers.«arxiv-2510.07509».hasSymmetricCondErrorOne_iff`,
  `Papers.«arxiv-2510.07509».viewOneError_eq_of_hasSymmetricCondErrorOne`,
  `Papers.«arxiv-2510.07509».viewTwoError_mixtureMeasureOne_eq`,
  `Papers.«arxiv-2510.07509».cotraining_one_step_expected_error_two_le`: symmetric view-2
  retraining support, including equality between population view error and symmetric conditional
  error rate, first-view pseudo-label pushforward $D_{\mathrm{pl}}^{(1)}$ and retraining mixture
  $D_{\mathrm{mix}}^{(1)}$, exact view-2 mixture error identity, and Bayes-floor expected error
  bound for retraining view 2.

## Source correspondence

Formalizes Lemma 3.4 (`\label{lem1}`, compiled lines 237–249 and 554–579) in Section 3.2 of
Tianyu Bell Pan and Damon L. Woodard, *Efficient Generalization via Multimodal Co-Training under
Data Scarcity and Distribution Shift*, `arXiv:2510.07509v1`. Iterative convergence (Theorem 3.5,
`\label{theo1}`) lives in `Papers.«arxiv-2510.07509».IterativeConvergence`.

## Source notes

Statement discrepancies in `arXiv:2510.07509v1` (`templateArxiv.tex`,
lines 237–249 and 554–579) resolved in the repaired Lemma 3.4 theorems:
1. In `\label{lem1}` (lines 559–561), the Bayes error on $D_{\mathrm{pl}}$ is identified with
   $\epsilon^{(2)}$ and the mixture risk bound omits the $(1 - 2\alpha\eta_2)$ contraction
   factor and the hypothesis-class sufficiency floor $\epsilon_{\mathrm{suff}}$; line 575 also
   reduces $(1 - \alpha)\epsilon^{(1)} + \alpha\epsilon^{(2)} + \frac{\alpha}{2}(\epsilon^{(1)} -
   \epsilon^{(2)})$ to $\epsilon^{(1)}$ instead of
   $(1 - \frac{\alpha}{2})\epsilon^{(1)} + \frac{\alpha}{2}\epsilon^{(2)} < \epsilon^{(1)}$.
-/

@[expose] public section

namespace Papers.arxiv_2510_07509

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### 1. Pseudo-Label Distribution and Retraining Mixture -/

section PseudoLabelAndMixture
variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]

private lemma measurable_pseudoLabelMap {h₂ : X₂ → Bool} (hh₂ : Measurable h₂) :
    Measurable (fun z : X₁ × X₂ × Bool ↦ (z.1, z.2.1, h₂ z.2.1)) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (hh₂.comp (measurable_fst.comp measurable_snd)))

/-- Pseudo-label pushforward distribution $D_{\mathrm{pl}}$ obtained by drawing
$(x^{(1)}, x^{(2)}, y) \sim P$ and replacing the true label $y$ with $h^{(2)}(x^{(2)})$. -/
noncomputable def pseudoLabelMeasure (P : Measure (X₁ × X₂ × Bool)) (h₂ : X₂ → Bool) :
    Measure (X₁ × X₂ × Bool) :=
  P.map (fun z ↦ (z.1, z.2.1, h₂ z.2.1))

/-- Definitional expansion of `pseudoLabelMeasure`. -/
lemma pseudoLabelMeasure_def (P : Measure (X₁ × X₂ × Bool)) (h₂ : X₂ → Bool) :
    pseudoLabelMeasure P h₂ = P.map (fun z ↦ (z.1, z.2.1, h₂ z.2.1)) :=
  rfl

/-- Pushforward along a measurable second-view classifier preserves probability measures. -/
instance instIsProbabilityMeasurePseudoLabelMeasure (P : Measure (X₁ × X₂ × Bool))
    [IsProbabilityMeasure P] {h₂ : X₂ → Bool} [hh₂ : Fact (Measurable h₂)] :
    IsProbabilityMeasure (pseudoLabelMeasure P h₂) := by
  rw [pseudoLabelMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_pseudoLabelMap hh₂.out).aemeasurable).mpr inferInstance

/-- Retraining mixture distribution $D_{\mathrm{mix}} = (1 - \alpha) P + \alpha D_{\mathrm{pl}}$
combining true-labeled examples from $P$ with pseudo-labeled examples from `pseudoLabelMeasure`. -/
noncomputable def mixtureMeasure (P : Measure (X₁ × X₂ × Bool)) (h₂ : X₂ → Bool) (α : ℝ) :
    Measure (X₁ × X₂ × Bool) :=
  ENNReal.ofReal (1 - α) • P + ENNReal.ofReal α • pseudoLabelMeasure P h₂

/-- Definitional expansion of `mixtureMeasure`. -/
lemma mixtureMeasure_def (P : Measure (X₁ × X₂ × Bool)) (h₂ : X₂ → Bool) (α : ℝ) :
    mixtureMeasure P h₂ α =
      ENNReal.ofReal (1 - α) • P + ENNReal.ofReal α • pseudoLabelMeasure P h₂ :=
  rfl

/-- For $\alpha \in [0, 1]$ and measurable $h^{(2)}$, `mixtureMeasure P h₂ α` is a probability
measure whenever $P$ is a probability measure. -/
theorem isProbabilityMeasure_mixtureMeasure (P : Measure (X₁ × X₂ × Bool))
    [IsProbabilityMeasure P] {h₂ : X₂ → Bool} (hh₂ : Measurable h₂)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    IsProbabilityMeasure (mixtureMeasure P h₂ α) := by
  refine ⟨?_⟩
  have : Fact (Measurable h₂) := ⟨hh₂⟩
  have hprob : IsProbabilityMeasure (pseudoLabelMeasure P h₂) := inferInstance
  rw [mixtureMeasure_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hα₁) hα₀, sub_add_cancel, ENNReal.ofReal_one]

/-- The first-view 0–1 error of $h^{(1)}$ under the pseudo-label distribution
`pseudoLabelMeasure P h₂` equals the population view disagreement rate $d(h^{(1)}, h^{(2)})$. -/
theorem viewOneError_pseudoLabelMeasure_eq (P : Measure (X₁ × X₂ × Bool)) [IsFiniteMeasure P]
    {h₁ : X₁ → Bool} {h₂ : X₂ → Bool} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) :
    viewOneError (pseudoLabelMeasure P h₂) h₁ = disagreementRate P h₁ h₂ := by
  have hfin : IsFiniteMeasure (pseudoLabelMeasure P h₂) := by
    rw [pseudoLabelMeasure_def]
    exact Measure.isFiniteMeasure_map P _
  let E : Set (X₁ × X₂ × Bool) := {z | h₁ z.1 ≠ z.2.2}
  have hE : MeasurableSet E := measurableSet_errorEvent (hh₁.comp measurable_fst)
  rw [viewOneError_eq_measureReal (pseudoLabelMeasure P h₂) hh₁,
    disagreementRate_eq_measureReal P hh₁ hh₂]
  change (pseudoLabelMeasure P h₂).real E = P.real {z : X₁ × X₂ × Bool | h₁ z.1 ≠ h₂ z.2.1}
  rw [Measure.real, Measure.real]
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (pseudoLabelMeasure P h₂) E)
    (measure_ne_top P {z : X₁ × X₂ × Bool | h₁ z.1 ≠ h₂ z.2.1})).mpr ?_
  rw [pseudoLabelMeasure_def, Measure.map_apply (measurable_pseudoLabelMap hh₂) hE]
  rfl

/-- Convex decomposition of the first-view 0–1 error on `mixtureMeasure P h₂ α` for
$\alpha \in [0, 1]$: `viewOneError (mixtureMeasure P h₂ α) h₁` equals
`(1 - α) * viewOneError P h₁ + α * disagreementRate P h₁ h₂`. -/
theorem viewOneError_mixtureMeasure_decomp (P : Measure (X₁ × X₂ × Bool)) [IsFiniteMeasure P]
    {h₁ : X₁ → Bool} {h₂ : X₂ → Bool} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    viewOneError (mixtureMeasure P h₂ α) h₁ =
      (1 - α) * viewOneError P h₁ + α * disagreementRate P h₁ h₂ := by
  have hfin : IsFiniteMeasure (pseudoLabelMeasure P h₂) := by
    rw [pseudoLabelMeasure_def]
    exact Measure.isFiniteMeasure_map P _
  let E : Set (X₁ × X₂ × Bool) := {z | h₁ z.1 ≠ z.2.2}
  have h1 : (ENNReal.ofReal (1 - α) • P) E ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P E)
  have h2 : (ENNReal.ofReal α • pseudoLabelMeasure P h₂) E ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (pseudoLabelMeasure P h₂) E)
  rw [viewOneError_eq_measureReal (mixtureMeasure P h₂ α) hh₁,
    viewOneError_eq_measureReal P hh₁, ← viewOneError_pseudoLabelMeasure_eq P hh₁ hh₂,
    viewOneError_eq_measureReal (pseudoLabelMeasure P h₂) hh₁]
  change (mixtureMeasure P h₂ α).real E =
    (1 - α) * P.real E + α * (pseudoLabelMeasure P h₂).real E
  rw [mixtureMeasure_def, measureReal_add_apply h1 h2, Measure.real, Measure.real,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hα₁),
    ENNReal.toReal_ofReal hα₀, Measure.real, Measure.real]

end PseudoLabelAndMixture

/-! ### 2. Symmetric Class-Conditional Error and Mixture Risk Identity -/

section MixtureRiskIdentity
variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]

/-- Symmetric class-conditional error rate $\eta_2 \in [0, 1]$ for a second-view classifier
$h^{(2)} : \mathcal{X}_2 \to \{0,1\}$: for each Boolean label $y$,
$P(h^{(2)}(X_2) \neq Y \land Y = y) = \eta_2 \, P(Y = y)$. -/
def HasSymmetricCondErrorTwo (P : Measure (X₁ × X₂ × Bool)) (h₂ : X₂ → Bool) (η₂ : ℝ) : Prop :=
  0 ≤ η₂ ∧ η₂ ≤ 1 ∧
    ∀ y : Bool, P.real {z : X₁ × X₂ × Bool | h₂ z.2.1 ≠ z.2.2 ∧ z.2.2 = y} =
      η₂ * P.real {z : X₁ × X₂ × Bool | z.2.2 = y}

/-- Definitional expansion of `HasSymmetricCondErrorTwo`. -/
lemma hasSymmetricCondErrorTwo_def (P : Measure (X₁ × X₂ × Bool)) (h₂ : X₂ → Bool) (η₂ : ℝ) :
    HasSymmetricCondErrorTwo P h₂ η₂ =
      (0 ≤ η₂ ∧ η₂ ≤ 1 ∧
        ∀ y : Bool, P.real {z : X₁ × X₂ × Bool | h₂ z.2.1 ≠ z.2.2 ∧ z.2.2 = y} =
          η₂ * P.real {z : X₁ × X₂ × Bool | z.2.2 = y}) :=
  rfl

/-- Characterization of `HasSymmetricCondErrorTwo`. -/
@[simp, grind =]
theorem hasSymmetricCondErrorTwo_iff {P : Measure (X₁ × X₂ × Bool)} {h₂ : X₂ → Bool} {η₂ : ℝ} :
    HasSymmetricCondErrorTwo P h₂ η₂ ↔
      0 ≤ η₂ ∧ η₂ ≤ 1 ∧
        ∀ y : Bool, P.real {z : X₁ × X₂ × Bool | h₂ z.2.1 ≠ z.2.2 ∧ z.2.2 = y} =
          η₂ * P.real {z : X₁ × X₂ × Bool | z.2.2 = y} :=
  Iff.rfl

private lemma measureReal_viewOne_slice_add (P : Measure (X₁ × X₂ × Bool)) [IsFiniteMeasure P]
    {A : Set X₁} (hA : MeasurableSet A) (y : Bool) :
    P.real (A ×ˢ (Set.univ : Set X₂) ×ˢ {y}) + P.real (Aᶜ ×ˢ (Set.univ : Set X₂) ×ˢ {y}) =
      P.real ((Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ {y}) := by
  have hdisj : Disjoint (A ×ˢ (Set.univ : Set X₂) ×ˢ {y})
      (Aᶜ ×ˢ (Set.univ : Set X₂) ×ˢ {y}) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    exact h2.1 h1.1
  have hunion : (A ×ˢ (Set.univ : Set X₂) ×ˢ {y}) ∪
      (Aᶜ ×ˢ (Set.univ : Set X₂) ×ˢ {y}) =
      (Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ {y} := by
    ext z
    simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ,
      Set.mem_singleton_iff, true_and]
    tauto
  rw [← hunion, measureReal_union hdisj
    (hA.compl.prod (MeasurableSet.univ.prod (MeasurableSet.singleton y)))]

private lemma measureReal_viewTwo_slice_add (P : Measure (X₁ × X₂ × Bool)) [IsFiniteMeasure P]
    {B : Set X₂} (hB : MeasurableSet B) (y : Bool) :
    P.real ((Set.univ : Set X₁) ×ˢ B ×ˢ {y}) + P.real ((Set.univ : Set X₁) ×ˢ Bᶜ ×ˢ {y}) =
      P.real ((Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ {y}) := by
  have hdisj : Disjoint ((Set.univ : Set X₁) ×ˢ B ×ˢ {y})
      ((Set.univ : Set X₁) ×ˢ Bᶜ ×ˢ {y}) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    exact h2.2.1 h1.2.1
  have hunion : ((Set.univ : Set X₁) ×ˢ B ×ˢ {y}) ∪
      ((Set.univ : Set X₁) ×ˢ Bᶜ ×ˢ {y}) =
      (Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ {y} := by
    ext z
    simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ,
      Set.mem_singleton_iff, true_and]
    tauto
  rw [← hunion, measureReal_union hdisj
    (MeasurableSet.univ.prod (hB.compl.prod (MeasurableSet.singleton y)))]

private lemma disagreementRate_slice_eq (P : Measure (X₁ × X₂ × Bool)) [IsFiniteMeasure P]
    (hIndep : AreViewsCondIndep P) {h₁ : X₁ → Bool} {h₂ : X₂ → Bool}
    (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) {η₂ : ℝ}
    (hη : HasSymmetricCondErrorTwo P h₂ η₂) (y : Bool) :
    P.real (({x₁ : X₁ | h₁ x₁ = y} ×ˢ {x₂ : X₂ | h₂ x₂ ≠ y} ×ˢ {y}) ∪
        ({x₁ : X₁ | h₁ x₁ ≠ y} ×ˢ {x₂ : X₂ | h₂ x₂ = y} ×ˢ {y})) =
      η₂ * P.real ((Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ {y}) +
        (1 - 2 * η₂) * P.real ({x₁ : X₁ | h₁ x₁ ≠ y} ×ˢ (Set.univ : Set X₂) ×ˢ {y}) := by
  let A₀ : Set X₁ := {x₁ | h₁ x₁ = y}
  let A₁ : Set X₁ := {x₁ | h₁ x₁ ≠ y}
  let B₀ : Set X₂ := {x₂ | h₂ x₂ = y}
  let B₁ : Set X₂ := {x₂ | h₂ x₂ ≠ y}
  let S : Set (X₁ × X₂ × Bool) := (Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ {y}
  have hA₀ : MeasurableSet A₀ := hh₁ (MeasurableSet.singleton y)
  have hA₁ : MeasurableSet A₁ := hA₀.compl
  have hB₀ : MeasurableSet B₀ := hh₂ (MeasurableSet.singleton y)
  have hB₁ : MeasurableSet B₁ := hB₀.compl
  have hdisj : Disjoint (A₀ ×ˢ B₁ ×ˢ {y}) (A₁ ×ˢ B₀ ×ˢ {y}) := by
    rw [Set.disjoint_left]
    intro z hz0 hz1
    exact hz1.1 hz0.1
  have hmeas1 : MeasurableSet (A₁ ×ˢ B₀ ×ˢ {y}) :=
    hA₁.prod (hB₀.prod (MeasurableSet.singleton y))
  rw [measureReal_union hdisj hmeas1]
  by_cases hpy : P.real S = 0
  · have hPS : P S = 0 := (measureReal_eq_zero_iff (measure_ne_top P S)).mp hpy
    have hnull : ∀ E : Set (X₁ × X₂ × Bool), E ⊆ S → P.real E = 0 := fun E hES ↦
      (measureReal_eq_zero_iff (measure_ne_top P E)).mpr (measure_mono_null hES hPS)
    have h1 : P.real (A₀ ×ˢ B₁ ×ˢ {y}) = 0 :=
      hnull _ (Set.prod_mono (Set.subset_univ _) (Set.prod_mono (Set.subset_univ _) Subset.rfl))
    have h2 : P.real (A₁ ×ˢ B₀ ×ˢ {y}) = 0 :=
      hnull _ (Set.prod_mono (Set.subset_univ _) (Set.prod_mono (Set.subset_univ _) Subset.rfl))
    have h3 : P.real (A₁ ×ˢ (Set.univ : Set X₂) ×ˢ {y}) = 0 :=
      hnull _ (Set.prod_mono (Set.subset_univ _) Subset.rfl)
    rw [h1, h2, hpy, h3]
    ring
  · have hsumA : P.real (A₀ ×ˢ (Set.univ : Set X₂) ×ˢ {y}) +
        P.real (A₁ ×ˢ (Set.univ : Set X₂) ×ˢ {y}) = P.real S :=
      measureReal_viewOne_slice_add P hA₀ y
    have hsumB : P.real ((Set.univ : Set X₁) ×ˢ B₀ ×ˢ {y}) +
        P.real ((Set.univ : Set X₁) ×ˢ B₁ ×ˢ {y}) = P.real S :=
      measureReal_viewTwo_slice_add P hB₀ y
    have hB1_eq : (Set.univ : Set X₁) ×ˢ B₁ ×ˢ {y} =
        {z : X₁ × X₂ × Bool | h₂ z.2.1 ≠ z.2.2 ∧ z.2.2 = y} := by
      ext z
      simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and, Set.mem_ofPred_eq,
        B₁]
      exact ⟨fun ⟨h, hy⟩ ↦ ⟨hy ▸ h, hy⟩, fun ⟨h, hy⟩ ↦ ⟨hy ▸ h, hy⟩⟩
    have hS_eq : S = {z : X₁ × X₂ × Bool | z.2.2 = y} := by
      ext z
      simp [S]
    have hpB1 : P.real ((Set.univ : Set X₁) ×ˢ B₁ ×ˢ {y}) = η₂ * P.real S := by
      rw [hB1_eq, hS_eq]
      exact (hasSymmetricCondErrorTwo_iff.mp hη).2.2 y
    have hpB0 : P.real ((Set.univ : Set X₁) ×ˢ B₀ ×ˢ {y}) = (1 - η₂) * P.real S := by linarith
    have hpA0 : P.real (A₀ ×ˢ (Set.univ : Set X₂) ×ˢ {y}) =
        P.real S - P.real (A₁ ×ˢ (Set.univ : Set X₂) ×ˢ {y}) := by
      linarith
    have hind1 := measureReal_inter_eq_mul_of_areViewsCondIndep hIndep hA₀ hB₁ y
    have hind2 := measureReal_inter_eq_mul_of_areViewsCondIndep hIndep hA₁ hB₀ y
    have hrect1 : P.real (A₀ ×ˢ B₁ ×ˢ {y}) =
        η₂ * (P.real S - P.real (A₁ ×ˢ (Set.univ : Set X₂) ×ˢ {y})) := by
      refine mul_right_cancel₀ hpy ?_
      rw [hind1, hpA0, hpB1]
      ring
    have hrect2 : P.real (A₁ ×ˢ B₀ ×ˢ {y}) =
        (1 - η₂) * P.real (A₁ ×ˢ (Set.univ : Set X₂) ×ˢ {y}) := by
      refine mul_right_cancel₀ hpy ?_
      rw [hind2, hpB0]
      ring
    rw [hrect1, hrect2]
    ring

/-- **Angluin–Laird / Blum–Mitchell Disagreement Identity**: under class-conditional independence
of views given $Y$ and symmetric class-conditional error rate $\eta_2$ for $h^{(2)}$,
`disagreementRate P h₁ h₂ = η₂ + (1 - 2 * η₂) * viewOneError P h₁`. -/
theorem disagreementRate_eq_of_areViewsCondIndep (P : Measure (X₁ × X₂ × Bool))
    [IsProbabilityMeasure P] (hIndep : AreViewsCondIndep P)
    {h₁ : X₁ → Bool} {h₂ : X₂ → Bool} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    {η₂ : ℝ} (hη : HasSymmetricCondErrorTwo P h₂ η₂) :
    disagreementRate P h₁ h₂ = η₂ + (1 - 2 * η₂) * viewOneError P h₁ := by
  let D : Bool → Set (X₁ × X₂ × Bool) := fun y ↦
    ({x₁ : X₁ | h₁ x₁ = y} ×ˢ {x₂ : X₂ | h₂ x₂ ≠ y} ×ˢ {y}) ∪
      ({x₁ : X₁ | h₁ x₁ ≠ y} ×ˢ {x₂ : X₂ | h₂ x₂ = y} ×ˢ {y})
  have hD_meas : ∀ y : Bool, MeasurableSet (D y) := fun y ↦
    ((hh₁ (MeasurableSet.singleton y)).prod
      ((hh₂ (MeasurableSet.singleton y)).compl.prod (MeasurableSet.singleton y))).union
      (((hh₁ (MeasurableSet.singleton y)).compl).prod
        ((hh₂ (MeasurableSet.singleton y)).prod (MeasurableSet.singleton y)))
  have hdisjD : Disjoint (D true) (D false) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    have hy1 : z.2.2 = true := by rcases h1 with h | h <;> exact h.2.2
    have hy2 : z.2.2 = false := by rcases h2 with h | h <;> exact h.2.2
    exact Bool.noConfusion (hy1.symm.trans hy2)
  have hunionD : D true ∪ D false = {z : X₁ × X₂ × Bool | h₁ z.1 ≠ h₂ z.2.1} := by
    ext z
    cases hz : z.2.2 <;> cases h1 : h₁ z.1 <;> cases h2 : h₂ z.2.1 <;>
      simp [D, hz, h1, h2]
  have hdisj_err : Disjoint ({x₁ : X₁ | h₁ x₁ ≠ true} ×ˢ (Set.univ : Set X₂) ×ˢ {true})
      ({x₁ : X₁ | h₁ x₁ ≠ false} ×ˢ (Set.univ : Set X₂) ×ˢ {false}) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    exact Bool.noConfusion (h1.2.2.symm.trans h2.2.2)
  have hunion_err : ({x₁ : X₁ | h₁ x₁ ≠ true} ×ˢ (Set.univ : Set X₂) ×ˢ {true}) ∪
      ({x₁ : X₁ | h₁ x₁ ≠ false} ×ˢ (Set.univ : Set X₂) ×ˢ {false}) =
      {z : X₁ × X₂ × Bool | h₁ z.1 ≠ z.2.2} := by
    ext z
    cases hz : z.2.2 <;> cases h1 : h₁ z.1 <;> simp [hz, h1]
  have herr_sum :
      P.real ({x₁ : X₁ | h₁ x₁ ≠ true} ×ˢ (Set.univ : Set X₂) ×ˢ {true}) +
        P.real ({x₁ : X₁ | h₁ x₁ ≠ false} ×ˢ (Set.univ : Set X₂) ×ˢ {false}) =
      viewOneError P h₁ := by
    rw [viewOneError_eq_measureReal P hh₁, ← hunion_err, measureReal_union hdisj_err
      ((hh₁ (MeasurableSet.singleton false)).compl.prod
        (MeasurableSet.univ.prod (MeasurableSet.singleton false)))]
  have hdisjY : Disjoint ((Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ {true})
      ((Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ {false}) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    exact Bool.noConfusion (h1.2.2.symm.trans h2.2.2)
  have hunionY : ((Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ {true}) ∪
      ((Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ {false}) =
      (Set.univ : Set (X₁ × X₂ × Bool)) := by
    ext z
    cases hz : z.2.2 <;> simp [hz]
  have hY_sum :
      P.real ((Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ {true}) +
        P.real ((Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ {false}) = 1 := by
    rw [← measureReal_union hdisjY
      (MeasurableSet.univ.prod (MeasurableSet.univ.prod (MeasurableSet.singleton false))),
      hunionY, probReal_univ]
  rw [disagreementRate_eq_measureReal P hh₁ hh₂, ← hunionD,
    measureReal_union hdisjD (hD_meas false)]
  have hT := disagreementRate_slice_eq P hIndep hh₁ hh₂ hη true
  have hF := disagreementRate_slice_eq P hIndep hh₁ hh₂ hη false
  change P.real (D true) + P.real (D false) = η₂ + (1 - 2 * η₂) * viewOneError P h₁
  rw [hT, hF, ← herr_sum]
  linear_combination η₂ * hY_sum

/-- **Mixture Risk Identity**: under class-conditional independence of views given $Y$ and
symmetric class-conditional error rate $\eta_2$ for $h^{(2)}$, for $\alpha \in [0, 1]$,
`viewOneError (mixtureMeasure P h₂ α) h₁ = α * η₂ + (1 - 2 * α * η₂) * viewOneError P h₁`. -/
theorem viewOneError_mixtureMeasure_eq (P : Measure (X₁ × X₂ × Bool)) [IsProbabilityMeasure P]
    (hIndep : AreViewsCondIndep P) {h₁ : X₁ → Bool} {h₂ : X₂ → Bool}
    (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) {η₂ : ℝ}
    (hη : HasSymmetricCondErrorTwo P h₂ η₂) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    viewOneError (mixtureMeasure P h₂ α) h₁ =
      α * η₂ + (1 - 2 * α * η₂) * viewOneError P h₁ := by
  rw [viewOneError_mixtureMeasure_decomp P hh₁ hh₂ hα₀ hα₁,
    disagreementRate_eq_of_areViewsCondIndep P hIndep hh₁ hh₂ hη]
  ring

end MixtureRiskIdentity

/-! ### 3. Finite-Sample VC Excess-Risk Bound and Expected Improvement -/

section ExpectedImprovement
variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]

/-- **Finite-Sample VC Excess-Risk Bound** for approximate empirical risk minimization on $N \ge 1$
i.i.d. draws from any probability distribution $D$ over $\mathcal{X}_1 \times \mathcal{X}_2
\times \{0,1\}$. -/
theorem expected_viewOneError_retrain_le (D : Measure (X₁ × X₂ × Bool)) [IsProbabilityMeasure D]
    {ℋ₁ : Set (X₁ → Bool)} (hcount : ℋ₁.Countable) (hmeas : ∀ h₁ ∈ ℋ₁, Measurable h₁)
    {d₁ : ℕ} (hvc : HasVCDimLe (viewOneSubsets ℋ₁) d₁)
    {hStar : X₁ → Bool} (hhStarMem : hStar ∈ ℋ₁) (hhStar : Measurable hStar)
    {N : ℕ} (hN : 1 ≤ N) {εOpt : ℝ} (hεOpt : 0 ≤ εOpt)
    (hRetrain : (Fin N → X₁ × X₂ × Bool) → (X₁ → Bool)) (hhRetrain : ∀ S, hRetrain S ∈ ℋ₁)
    (hint : Integrable (fun S ↦ viewOneError D (hRetrain S))
      (Measure.pi fun _ : Fin N ↦ D))
    (herm : ∀ S, empiricalError S (fun u ↦ hRetrain S u.1) ≤
      empiricalError S (fun u ↦ hStar u.1) + εOpt) :
    ∫ S : Fin N → X₁ × X₂ × Bool, viewOneError D (hRetrain S)
        ∂(Measure.pi fun _ : Fin N ↦ D) ≤
      viewOneError D hStar +
        4 * √(2 * ((d₁ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let 𝒞 : Set (Set (X₁ × X₂ × Bool)) := errorEventClass (viewOneJointClass ℋ₁)
  let ℱ : Set (X₁ × X₂ × Bool → ℝ) := indicatorClass 𝒞
  let μ : Measure (Fin N → X₁ × X₂ × Bool) := Measure.pi fun _ : Fin N ↦ D
  have hvc_err : HasVCDimLe 𝒞 d₁ :=
    hasVCDimLe_errorEventClass (hasBoundedVCDim_viewOneJointClass hvc)
  have hcount_err : 𝒞.Countable :=
    countable_errorEventClass (countable_viewOneJointClass hcount)
  have hmeas_err : ∀ C ∈ 𝒞, MeasurableSet C := by
    rintro C hC
    obtain ⟨h, hh, rfl⟩ := mem_errorEventClass_iff.mp hC
    obtain ⟨h₁, hh₁, rfl⟩ := mem_viewOneJointClass_iff.mp hh
    exact measurableSet_errorEvent ((hmeas h₁ hh₁).comp measurable_fst)
  have hℱ_count : ℱ.Countable := hcount_err.indicatorClass
  have hℱ_meas : ∀ f ∈ ℱ, Measurable f :=
    fun _ hf ↦ measurable_of_mem_indicatorClass hmeas_err hf
  have hℱ_int : ∀ f ∈ ℱ, Integrable f D := fun f hf ↦
    (integrable_const (1 : ℝ)).mono' (hℱ_meas f hf).aestronglyMeasurable
      (ae_of_all D fun z ↦ (Real.norm_eq_abs _).trans_le (abs_le_one_of_mem_indicatorClass hf z))
  have hℱ_osc : ∀ f ∈ ℱ, ∀ a b : X₁ × X₂ × Bool, |f a - f b| ≤ 1 :=
    fun _ hf a b ↦ abs_sub_le_one_of_mem_indicatorClass hf a b
  have hdisc : ∀ {h₁ : X₁ → Bool}, h₁ ∈ ℋ₁ → ∀ S : Fin N → X₁ × X₂ × Bool,
      |empiricalError S (fun u ↦ h₁ u.1) - viewOneError D h₁| ≤
        empiricalSupDiscrepancy D ℱ S := by
    intro h₁ hh₁ S
    let f : X₁ × X₂ × Bool → ℝ :=
      (errorEvent (fun u : X₁ × X₂ ↦ h₁ u.1)).indicator (1 : X₁ × X₂ × Bool → ℝ)
    have hf_mem : f ∈ ℱ := indicator_mem_indicatorClass
      (mem_errorEventClass_iff.mpr ⟨_, mem_viewOneJointClass_iff.mpr ⟨h₁, hh₁, rfl⟩, rfl⟩)
    have hemp : empiricalError S (fun u ↦ h₁ u.1) = empiricalExpectation S f :=
      empiricalError_eq_empiricalExpectation_indicator S (fun u ↦ h₁ u.1)
    have hpop : viewOneError D h₁ = ∫ z, f z ∂D := by
      rw [viewOneError_def, viewOneRisk_def, ← trueError_def, trueError_eq_integral_indicator D _]
    rw [hemp, hpop]
    exact abs_sub_le_empiricalSupDiscrepancy
      (bddAbove_empiricalSupDiscrepancy_of_osc D hℱ_int hℱ_osc S) hf_mem
  have hpw : ∀ S : Fin N → X₁ × X₂ × Bool, viewOneError D (hRetrain S) ≤
      viewOneError D hStar + 2 * empiricalSupDiscrepancy D ℱ S + εOpt := fun S ↦ by
    have h1 := (abs_le.mp (hdisc (hhRetrain S) S)).1
    have h2 := (abs_le.mp (hdisc hhStarMem S)).2
    linarith [herm S]
  let g : (Fin N → X₁ × X₂ × Bool) → ℝ :=
    fun S ↦ viewOneError D hStar + 2 * empiricalSupDiscrepancy D ℱ S + εOpt
  have hg_aestr : AEStronglyMeasurable g μ :=
    (aestronglyMeasurable_const.add
      ((measurable_empiricalSupDiscrepancy D hℱ_count hℱ_meas).aestronglyMeasurable.const_mul
        2)).add aestronglyMeasurable_const
  have hStar_le : viewOneError D hStar ≤ 1 := viewOneError_le_one D hhStar
  have hg_int : Integrable g μ := by
    refine (integrable_const (1 + 2 * 1 + εOpt)).mono' hg_aestr (ae_of_all μ fun S ↦ ?_)
    have hnn : 0 ≤ g S := add_nonneg (add_nonneg (viewOneError_nonneg D hStar)
      (mul_nonneg zero_le_two (empiricalSupDiscrepancy_nonneg D ℱ S))) hεOpt
    rw [Real.norm_of_nonneg hnn]
    linarith [hStar_le, empiricalSupDiscrepancy_le_of_osc D hℱ_int zero_le_one hℱ_osc S]
  have hint_sup : Integrable (empiricalSupDiscrepancy D ℱ) μ :=
    integrable_empiricalSupDiscrepancy_of_osc D hℱ_count hℱ_meas hℱ_int zero_le_one hℱ_osc
  have hint_g_eq : ∫ S, g S ∂μ =
      viewOneError D hStar + 2 * (∫ S, empiricalSupDiscrepancy D ℱ S ∂μ) + εOpt := by
    have h1 : ∫ S, (viewOneError D hStar + 2 * empiricalSupDiscrepancy D ℱ S + εOpt) ∂μ =
        ∫ S, (viewOneError D hStar + 2 * empiricalSupDiscrepancy D ℱ S) ∂μ + ∫ _, εOpt ∂μ :=
      integral_add ((integrable_const _).add (hint_sup.const_mul 2)) (integrable_const _)
    have h2 : ∫ S, (viewOneError D hStar + 2 * empiricalSupDiscrepancy D ℱ S) ∂μ =
        ∫ _, viewOneError D hStar ∂μ + ∫ S, 2 * empiricalSupDiscrepancy D ℱ S ∂μ :=
      integral_add (integrable_const _) (hint_sup.const_mul 2)
    have hconst : ∀ c : ℝ, ∫ _, c ∂μ = c := fun c ↦ by
      rw [integral_const, probReal_univ, one_smul]
    change ∫ S, (viewOneError D hStar + 2 * empiricalSupDiscrepancy D ℱ S + εOpt) ∂μ = _
    rw [h1, h2, integral_const_mul, hconst (viewOneError D hStar), hconst εOpt]
  have hmono : ∫ S, viewOneError D (hRetrain S) ∂μ ≤ ∫ S, g S ∂μ :=
    integral_mono hint hg_int hpw
  have hvc_sup : ∫ S, empiricalSupDiscrepancy D ℱ S ∂μ ≤
      2 * √(2 * ((d₁ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) :=
    hvc_err.integral_empiricalSupDiscrepancy_indicatorClass_fin_le D hN hcount_err hmeas_err
  linarith

/-- **Bayes-Floor Expected Error Bound** on the retraining mixture `mixtureMeasure P h₂ α`:
under conditional independence of views, view-1 sufficiency with threshold
$\varepsilon_{\mathrm{suff}}$, and symmetric class-conditional error $\eta_2 < 1/2$ for $h^{(2)}$,
for $\alpha \in (0, 1]$ and $N \ge 1$, the expected view-1 error of an
$\varepsilon_{\mathrm{opt}}$-ERM classifier satisfies
$$\mathbb{E}[\mathrm{viewOneError}(P, h_{\mathrm{retrain}}(S))] \le \varepsilon_{\mathrm{suff}} +
\frac{4\sqrt{2(d_1 \ln(N + 1) + \ln 2)/N} + \epsilon_{\mathrm{opt}}}{1 - 2\alpha\eta_2}.$$ -/
theorem cotraining_one_step_expected_error_le (P : Measure (X₁ × X₂ × Bool))
    [IsProbabilityMeasure P] (hIndep : AreViewsCondIndep P)
    {ℋ₁ : Set (X₁ → Bool)} (hcount : ℋ₁.Countable) (hmeas : ∀ h₁ ∈ ℋ₁, Measurable h₁)
    {d₁ : ℕ} (hvc : HasVCDimLe (viewOneSubsets ℋ₁) d₁)
    {εSuff : ℝ} (hSuff : IsViewOneSufficient P zeroOneLoss ℋ₁ εSuff)
    {h₂ : X₂ → Bool} (hh₂ : Measurable h₂) {η₂ : ℝ}
    (hη : HasSymmetricCondErrorTwo P h₂ η₂) (hη_lt : η₂ < 1 / 2)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {N : ℕ} (hN : 1 ≤ N)
    {εOpt : ℝ} (hεOpt : 0 ≤ εOpt)
    (hRetrain : (Fin N → X₁ × X₂ × Bool) → (X₁ → Bool)) (hhRetrain : ∀ S, hRetrain S ∈ ℋ₁)
    (hint : Integrable (fun S ↦ viewOneError P (hRetrain S))
      (Measure.pi fun _ : Fin N ↦ mixtureMeasure P h₂ α))
    (herm : ∀ S, ∀ h₁ ∈ ℋ₁, empiricalError S (fun u ↦ hRetrain S u.1) ≤
      empiricalError S (fun u ↦ h₁ u.1) + εOpt) :
    ∫ S : Fin N → X₁ × X₂ × Bool, viewOneError P (hRetrain S)
        ∂(Measure.pi fun _ : Fin N ↦ mixtureMeasure P h₂ α) ≤
      εSuff + (4 * √(2 * ((d₁ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt) /
        (1 - 2 * α * η₂) := by
  obtain ⟨hStar, hhStarMem, hhStarMeas, hRisk⟩ := isViewOneSufficient_iff.mp hSuff
  have hStar_err : viewOneError P hStar ≤ εSuff := by
    rw [viewOneError_def]
    exact hRisk
  have hprob : IsProbabilityMeasure (mixtureMeasure P h₂ α) :=
    isProbabilityMeasure_mixtureMeasure P hh₂ hα₀.le hα₁
  let μ : Measure (Fin N → X₁ × X₂ × Bool) :=
    Measure.pi fun _ : Fin N ↦ mixtureMeasure P h₂ α
  have hmix_retrain : ∀ S, viewOneError (mixtureMeasure P h₂ α) (hRetrain S) =
      α * η₂ + (1 - 2 * α * η₂) * viewOneError P (hRetrain S) := fun S ↦
    viewOneError_mixtureMeasure_eq P hIndep (hmeas (hRetrain S) (hhRetrain S))
      hh₂ hη hα₀.le hα₁
  have hint_mix : Integrable (fun S ↦ viewOneError (mixtureMeasure P h₂ α) (hRetrain S)) μ := by
    simp_rw [hmix_retrain]
    exact (integrable_const (α * η₂)).add (hint.const_mul (1 - 2 * α * η₂))
  have hvc_mix := expected_viewOneError_retrain_le (mixtureMeasure P h₂ α) hcount hmeas hvc
    hhStarMem hhStarMeas hN hεOpt hRetrain hhRetrain hint_mix
    (fun S ↦ herm S hStar hhStarMem)
  have hlhs : ∫ S, viewOneError (mixtureMeasure P h₂ α) (hRetrain S) ∂μ =
      α * η₂ + (1 - 2 * α * η₂) * ∫ S, viewOneError P (hRetrain S) ∂μ := by
    simp_rw [hmix_retrain]
    have h1 : ∫ S, (α * η₂ + (1 - 2 * α * η₂) * viewOneError P (hRetrain S)) ∂μ =
        ∫ _, (α * η₂) ∂μ + ∫ S, (1 - 2 * α * η₂) * viewOneError P (hRetrain S) ∂μ :=
      integral_add (integrable_const _) (hint.const_mul _)
    have hconst : ∫ _, (α * η₂) ∂μ = α * η₂ := by
      rw [integral_const, probReal_univ, one_smul]
    have hmul : ∫ S, (1 - 2 * α * η₂) * viewOneError P (hRetrain S) ∂μ =
        (1 - 2 * α * η₂) * ∫ S, viewOneError P (hRetrain S) ∂μ :=
      integral_const_mul _ _
    rw [h1, hconst, hmul]
  have hrhs_star : viewOneError (mixtureMeasure P h₂ α) hStar =
      α * η₂ + (1 - 2 * α * η₂) * viewOneError P hStar :=
    viewOneError_mixtureMeasure_eq P hIndep hhStarMeas hh₂ hη hα₀.le hα₁
  have hη₀ : 0 ≤ η₂ := (hasSymmetricCondErrorTwo_iff.mp hη).1
  have hprod_le : α * η₂ ≤ 1 * η₂ := mul_le_mul_of_nonneg_right hα₁ hη₀
  have hc_pos : 0 < 1 - 2 * α * η₂ := by linarith
  have hmul_le : (1 - 2 * α * η₂) * ∫ S, viewOneError P (hRetrain S) ∂μ ≤
      (1 - 2 * α * η₂) * viewOneError P hStar +
        (4 * √(2 * ((d₁ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt) := by
    linarith
  have hdiv_le : ∫ S, viewOneError P (hRetrain S) ∂μ ≤
      viewOneError P hStar +
        (4 * √(2 * ((d₁ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt) /
          (1 - 2 * α * η₂) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hc_pos]
    linarith
  exact hdiv_le.trans (add_le_add_left hStar_err _)

/-- Pure expectation-level convex combination improvement: if $\alpha > 0$, $e_2 < e_1$, and
$\xi \le \frac{\alpha}{2}(e_1 - e_2)$, then
$(1 - \alpha) e_1 + \alpha e_2 + \xi \le (1 - \frac{\alpha}{2}) e_1 + \frac{\alpha}{2} e_2 < e_1$.
-/
theorem expected_error_convex_improvement_of_excess_risk {α e₁ e₂ ξ : ℝ}
    (hα : 0 < α) (he : e₂ < e₁) (hξ : ξ ≤ (α / 2) * (e₁ - e₂)) :
    (1 - α) * e₁ + α * e₂ + ξ ≤ (1 - α / 2) * e₁ + (α / 2) * e₂ ∧
      (1 - α / 2) * e₁ + (α / 2) * e₂ < e₁ := by
  have hgap : 0 < (α / 2) * (e₁ - e₂) := mul_pos (half_pos hα) (sub_pos.mpr he)
  refine ⟨by linarith, by linarith⟩

/-- **One-Step Expected Error Improvement**: under conditional independence of views, view-1
sufficiency with $\varepsilon_{\mathrm{suff}} \le \eta_2 < \mathrm{viewOneError}(P, h_1)$ and
$\eta_2 < 1/2$, whenever the rescaled finite-sample excess risk satisfies
$$\frac{4\sqrt{2(d_1 \ln(N + 1) + \ln 2)/N} + \epsilon_{\mathrm{opt}}}{1 - 2\alpha\eta_2} \le
\frac{\alpha}{2}\bigl(\mathrm{viewOneError}(P, h_1) - \eta_2\bigr),$$
the effective step size $\alpha / 2 \in (0, 1]$ yields strict expected error improvement
$\mathbb{E}[\mathrm{viewOneError}(P, h_{\mathrm{retrain}}(S))] \le
(1 - \frac{\alpha}{2})\mathrm{viewOneError}(P, h_1) + \frac{\alpha}{2}\eta_2 <
\mathrm{viewOneError}(P, h_1)$. -/
theorem cotraining_one_step_expected_improvement (P : Measure (X₁ × X₂ × Bool))
    [IsProbabilityMeasure P] (hIndep : AreViewsCondIndep P)
    {ℋ₁ : Set (X₁ → Bool)} (hcount : ℋ₁.Countable) (hmeas : ∀ h₁ ∈ ℋ₁, Measurable h₁)
    {d₁ : ℕ} (hvc : HasVCDimLe (viewOneSubsets ℋ₁) d₁)
    {εSuff : ℝ} (hSuff : IsViewOneSufficient P zeroOneLoss ℋ₁ εSuff)
    {h₁ : X₁ → Bool} {h₂ : X₂ → Bool} (hh₂ : Measurable h₂)
    {η₂ : ℝ} (hη : HasSymmetricCondErrorTwo P h₂ η₂) (hη_lt : η₂ < 1 / 2)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {N : ℕ} (hN : 1 ≤ N)
    {εOpt : ℝ} (hεOpt : 0 ≤ εOpt)
    (hεSuff_le : εSuff ≤ η₂) (hη_lt_err : η₂ < viewOneError P h₁)
    (hExcess : (4 * √(2 * ((d₁ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt) /
      (1 - 2 * α * η₂) ≤ (α / 2) * (viewOneError P h₁ - η₂))
    (hRetrain : (Fin N → X₁ × X₂ × Bool) → (X₁ → Bool)) (hhRetrain : ∀ S, hRetrain S ∈ ℋ₁)
    (hint : Integrable (fun S ↦ viewOneError P (hRetrain S))
      (Measure.pi fun _ : Fin N ↦ mixtureMeasure P h₂ α))
    (herm : ∀ S, ∀ h₁' ∈ ℋ₁, empiricalError S (fun u ↦ hRetrain S u.1) ≤
      empiricalError S (fun u ↦ h₁' u.1) + εOpt) :
    α / 2 ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∫ S : Fin N → X₁ × X₂ × Bool, viewOneError P (hRetrain S)
          ∂(Measure.pi fun _ : Fin N ↦ mixtureMeasure P h₂ α) ≤
        (1 - α / 2) * viewOneError P h₁ + (α / 2) * η₂ ∧
      (1 - α / 2) * viewOneError P h₁ + (α / 2) * η₂ < viewOneError P h₁ := by
  refine ⟨⟨half_pos hα₀, by linarith⟩, ?_⟩
  have hbase := cotraining_one_step_expected_error_le P hIndep hcount hmeas hvc hSuff hh₂ hη
    hη_lt hα₀ hα₁ hN hεOpt hRetrain hhRetrain hint herm
  have hconv := expected_error_convex_improvement_of_excess_risk hα₀ hη_lt_err hExcess
  have h1_sub : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  have hη_le_mix : η₂ ≤ (1 - α) * viewOneError P h₁ + α * η₂ := by
    have hmul : (1 - α) * η₂ ≤ (1 - α) * viewOneError P h₁ :=
      mul_le_mul_of_nonneg_left hη_lt_err.le h1_sub
    linarith
  exact ⟨by linarith [hbase, hεSuff_le, hη_le_mix, hconv.1], hconv.2⟩

/-- **Existential One-Step Expected Error Improvement**: under the hypotheses of
`cotraining_one_step_expected_improvement`, there exists an effective step size
$\alpha' \in (0, 1]$ (witnessed by $\alpha' = \alpha / 2$) yielding strict expected error
improvement $\mathbb{E}[\mathrm{viewOneError}(P, h_{\mathrm{retrain}}(S))] \le
(1 - \alpha')\mathrm{viewOneError}(P, h_1) + \alpha'\eta_2 < \mathrm{viewOneError}(P, h_1)$. -/
theorem exists_alpha_cotraining_one_step_expected_improvement
    (P : Measure (X₁ × X₂ × Bool)) [IsProbabilityMeasure P] (hIndep : AreViewsCondIndep P)
    {ℋ₁ : Set (X₁ → Bool)} (hcount : ℋ₁.Countable) (hmeas : ∀ h₁ ∈ ℋ₁, Measurable h₁)
    {d₁ : ℕ} (hvc : HasVCDimLe (viewOneSubsets ℋ₁) d₁)
    {εSuff : ℝ} (hSuff : IsViewOneSufficient P zeroOneLoss ℋ₁ εSuff)
    {h₁ : X₁ → Bool} {h₂ : X₂ → Bool} (hh₂ : Measurable h₂)
    {η₂ : ℝ} (hη : HasSymmetricCondErrorTwo P h₂ η₂) (hη_lt : η₂ < 1 / 2)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {N : ℕ} (hN : 1 ≤ N)
    {εOpt : ℝ} (hεOpt : 0 ≤ εOpt)
    (hεSuff_le : εSuff ≤ η₂) (hη_lt_err : η₂ < viewOneError P h₁)
    (hExcess : (4 * √(2 * ((d₁ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt) /
      (1 - 2 * α * η₂) ≤ (α / 2) * (viewOneError P h₁ - η₂))
    (hRetrain : (Fin N → X₁ × X₂ × Bool) → (X₁ → Bool)) (hhRetrain : ∀ S, hRetrain S ∈ ℋ₁)
    (hint : Integrable (fun S ↦ viewOneError P (hRetrain S))
      (Measure.pi fun _ : Fin N ↦ mixtureMeasure P h₂ α))
    (herm : ∀ S, ∀ h₁' ∈ ℋ₁, empiricalError S (fun u ↦ hRetrain S u.1) ≤
      empiricalError S (fun u ↦ h₁' u.1) + εOpt) :
    ∃ α' ∈ Set.Ioc (0 : ℝ) 1,
      (∫ S : Fin N → X₁ × X₂ × Bool, viewOneError P (hRetrain S)
          ∂(Measure.pi fun _ : Fin N ↦ mixtureMeasure P h₂ α)) ≤
        (1 - α') * viewOneError P h₁ + α' * η₂ ∧
      (1 - α') * viewOneError P h₁ + α' * η₂ < viewOneError P h₁ :=
  ⟨α / 2, cotraining_one_step_expected_improvement P hIndep hcount hmeas hvc hSuff hh₂ hη
    hη_lt hα₀ hα₁ hN hεOpt hεSuff_le hη_lt_err hExcess hRetrain hhRetrain hint herm⟩

/-- **Asymptotic One-Step Expected Error Improvement** (Lemma 3.4, `\label{lem1}`, sufficiently
large sample size): under conditional independence of views, view-1 sufficiency with
$\varepsilon_{\mathrm{suff}} \le \eta_2 < \mathrm{viewOneError}(P, h_1)$, $\eta_2 < 1/2$, and
exact ERM retraining ($\varepsilon_{\mathrm{opt}} = 0$) over $N \ge 1$ i.i.d. draws from
`mixtureMeasure P h₂ α`, there exists $N_0 \ge 1$ such that for all $N \ge N_0$,
$\mathbb{E}[\mathrm{viewOneError}(P, h_{\mathrm{retrain}}(N, S))] \le
(1 - \frac{\alpha}{2})\mathrm{viewOneError}(P, h_1) + \frac{\alpha}{2}\eta_2 <
\mathrm{viewOneError}(P, h_1)$. -/
theorem exists_N_cotraining_one_step_expected_improvement
    (P : Measure (X₁ × X₂ × Bool)) [IsProbabilityMeasure P] (hIndep : AreViewsCondIndep P)
    {ℋ₁ : Set (X₁ → Bool)} (hcount : ℋ₁.Countable) (hmeas : ∀ h₁ ∈ ℋ₁, Measurable h₁)
    {d₁ : ℕ} (hvc : HasVCDimLe (viewOneSubsets ℋ₁) d₁)
    {εSuff : ℝ} (hSuff : IsViewOneSufficient P zeroOneLoss ℋ₁ εSuff)
    {h₁ : X₁ → Bool} {h₂ : X₂ → Bool} (hh₂ : Measurable h₂)
    {η₂ : ℝ} (hη : HasSymmetricCondErrorTwo P h₂ η₂) (hη_lt : η₂ < 1 / 2)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hεSuff_le : εSuff ≤ η₂) (hη_lt_err : η₂ < viewOneError P h₁)
    (hRetrain : ∀ N : ℕ, (Fin N → X₁ × X₂ × Bool) → (X₁ → Bool))
    (hhRetrain : ∀ N : ℕ, 1 ≤ N → ∀ S, hRetrain N S ∈ ℋ₁)
    (hint : ∀ N : ℕ, 1 ≤ N → Integrable (fun S ↦ viewOneError P (hRetrain N S))
      (Measure.pi fun _ : Fin N ↦ mixtureMeasure P h₂ α))
    (herm : ∀ N : ℕ, 1 ≤ N → ∀ S, ∀ h₁' ∈ ℋ₁,
      empiricalError S (fun u ↦ hRetrain N S u.1) ≤ empiricalError S (fun u ↦ h₁' u.1)) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (∫ S : Fin N → X₁ × X₂ × Bool, viewOneError P (hRetrain N S)
          ∂(Measure.pi fun _ : Fin N ↦ mixtureMeasure P h₂ α)) ≤
        (1 - α / 2) * viewOneError P h₁ + (α / 2) * η₂ ∧
      (1 - α / 2) * viewOneError P h₁ + (α / 2) * η₂ < viewOneError P h₁ := by
  have hη₀ : 0 ≤ η₂ := (hasSymmetricCondErrorTwo_iff.mp hη).1
  have hprod_le : α * η₂ ≤ 1 * η₂ := mul_le_mul_of_nonneg_right hα₁ hη₀
  have hc_pos : 0 < 1 - 2 * α * η₂ := by linarith
  have hgap_pos : 0 < (α / 2) * (viewOneError P h₁ - η₂) :=
    mul_pos (half_pos hα₀) (sub_pos.mpr hη_lt_err)
  let B : ℝ :=
    4 * √(2 * (4 * (d₁ : ℝ) + 1)) / ((1 - 2 * α * η₂) * ((α / 2) * (viewOneError P h₁ - η₂)))
  have hB_pos : 0 < B := by positivity
  obtain ⟨M, hM_gt⟩ := exists_nat_gt B
  have hM_pos : (0 : ℝ) < (M : ℝ) := hB_pos.trans hM_gt
  refine ⟨M ^ 4 + 1, Nat.le_add_left 1 _, fun N hN_ge ↦ ?_⟩
  have hN : 1 ≤ N := le_trans (Nat.le_add_left 1 _) hN_ge
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hM_pow_le_N : (M : ℝ) ^ 4 ≤ (N : ℝ) := by
    have hM4 : M ^ 4 ≤ N := le_trans (Nat.le_succ _) hN_ge
    exact_mod_cast hM4
  have hsqrtN_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hlog_N1 : Real.log ((N : ℝ) + 1) ≤ 4 * √(N : ℝ) := by
    let y : ℝ := √((N : ℝ) + 1)
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (by linarith)
    have hy_sq : y ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by linarith)
    have hlog_eq : Real.log ((N : ℝ) + 1) = 2 * Real.log y := by
      rw [← hy_sq, Real.log_pow]
      ring
    have hlog_le_y : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
    have hy_le : y ≤ 2 * √(N : ℝ) := by
      have hN1_le : (N : ℝ) + 1 ≤ 4 * (N : ℝ) := by linarith
      calc y = √((N : ℝ) + 1) := rfl
        _ ≤ √(4 * (N : ℝ)) := Real.sqrt_le_sqrt hN1_le
        _ = √(2 ^ 2 * (N : ℝ)) := by norm_num
        _ = 2 * √(N : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    linarith
  have h1_le_sqrtN : (1 : ℝ) ≤ √(N : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hN_ge_one
  have hnum_le : (d₁ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2 ≤
      (4 * (d₁ : ℝ) + 1) * √(N : ℝ) := by
    have h1 : (d₁ : ℝ) * Real.log ((N : ℝ) + 1) ≤ (d₁ : ℝ) * (4 * √(N : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_N1 (Nat.cast_nonneg d₁)
    have h2 : Real.log 2 ≤ √(N : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2)).trans (by linarith)
    linarith
  have hfrac_le : ((d₁ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / (N : ℝ) ≤
      (4 * (d₁ : ℝ) + 1) / √(N : ℝ) := by
    rw [div_le_div_iff₀ hN_pos hsqrtN_pos]
    calc ((d₁ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) * √(N : ℝ)
        ≤ ((4 * (d₁ : ℝ) + 1) * √(N : ℝ)) * √(N : ℝ) :=
          mul_le_mul_of_nonneg_right hnum_le hsqrtN_pos.le
      _ = (4 * (d₁ : ℝ) + 1) * (√(N : ℝ) * √(N : ℝ)) := by ring
      _ = (4 * (d₁ : ℝ) + 1) * (N : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]
  have hM2_le_sqrtN : (M : ℝ) ^ 2 ≤ √(N : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 2)]
    exact Real.sqrt_le_sqrt (by linarith [show ((M : ℝ) ^ 2) ^ 2 = (M : ℝ) ^ 4 by ring])
  have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have hfrac_M : 2 * ((d₁ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / (N : ℝ) ≤
      2 * (4 * (d₁ : ℝ) + 1) / (M : ℝ) ^ 2 := by
    rw [mul_div_assoc]
    calc 2 * (((d₁ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / (N : ℝ))
        ≤ 2 * ((4 * (d₁ : ℝ) + 1) / √(N : ℝ)) :=
          mul_le_mul_of_nonneg_left hfrac_le (by positivity)
      _ ≤ 2 * ((4 * (d₁ : ℝ) + 1) / (M : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) hM2_pos hM2_le_sqrtN) (by positivity)
      _ = 2 * (4 * (d₁ : ℝ) + 1) / (M : ℝ) ^ 2 := by ring
  have hsqrt_le : √(2 * ((d₁ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / (N : ℝ)) ≤
      √(2 * (4 * (d₁ : ℝ) + 1)) / (M : ℝ) := by
    calc √(2 * ((d₁ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / (N : ℝ))
        ≤ √(2 * (4 * (d₁ : ℝ) + 1) / (M : ℝ) ^ 2) := Real.sqrt_le_sqrt hfrac_M
      _ = √(2 * (4 * (d₁ : ℝ) + 1)) / √((M : ℝ) ^ 2) := Real.sqrt_div (by positivity) _
      _ = √(2 * (4 * (d₁ : ℝ) + 1)) / (M : ℝ) := by rw [Real.sqrt_sq hM_pos.le]
  have hExcess :
      (4 * √(2 * ((d₁ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / (N : ℝ)) + 0) /
        (1 - 2 * α * η₂) ≤ (α / 2) * (viewOneError P h₁ - η₂) := by
    rw [add_zero]
    have h1 :
        4 * √(2 * ((d₁ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / (N : ℝ)) /
          (1 - 2 * α * η₂) ≤
          (4 * (√(2 * (4 * (d₁ : ℝ) + 1)) / (M : ℝ))) / (1 - 2 * α * η₂) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) hc_pos.le
    have h2 :
        (4 * (√(2 * (4 * (d₁ : ℝ) + 1)) / (M : ℝ))) / (1 - 2 * α * η₂) =
          (4 * √(2 * (4 * (d₁ : ℝ) + 1)) / (1 - 2 * α * η₂)) / (M : ℝ) := by ring
    have h3 :
        (4 * √(2 * (4 * (d₁ : ℝ) + 1)) / (1 - 2 * α * η₂)) / (M : ℝ) ≤
          (α / 2) * (viewOneError P h₁ - η₂) := by
      have hM_mul := (div_lt_iff₀ (mul_pos hc_pos hgap_pos)).mp hM_gt
      rw [div_le_iff₀ hM_pos, div_le_iff₀ hc_pos]
      exact hM_mul.le.trans_eq (by ring)
    exact h1.trans (h2.trans_le h3)
  have himp := cotraining_one_step_expected_improvement P hIndep hcount hmeas hvc hSuff hh₂
    hη hη_lt hα₀ hα₁ hN le_rfl hεSuff_le hη_lt_err hExcess (hRetrain N) (hhRetrain N hN)
    (hint N hN) (fun S h₁' hh₁' ↦ by simpa using herm N hN S h₁' hh₁')
  exact himp.2

end ExpectedImprovement

/-! ### 4. Symmetric View-2 Retraining Support -/

private def swapViewsEquiv (X₁ X₂ : Type*) [MeasurableSpace X₁] [MeasurableSpace X₂] :
    (X₁ × X₂ × Bool) ≃ᵐ (X₂ × X₁ × Bool) where
  toFun z := (z.2.1, z.1, z.2.2)
  invFun z := (z.2.1, z.1, z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun := (measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

section ViewTwoRetraining
variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]

private lemma measurable_pseudoLabelMapOne {h₁ : X₁ → Bool} (hh₁ : Measurable h₁) :
    Measurable (fun z : X₁ × X₂ × Bool ↦ (z.1, z.2.1, h₁ z.1)) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (hh₁.comp measurable_fst))

/-- Pseudo-label pushforward distribution $D_{\mathrm{pl}}^{(1)}$ obtained by drawing
$(x^{(1)}, x^{(2)}, y) \sim P$ and replacing the true label $y$ with $h^{(1)}(x^{(1)})$. -/
noncomputable def pseudoLabelMeasureOne (P : Measure (X₁ × X₂ × Bool)) (h₁ : X₁ → Bool) :
    Measure (X₁ × X₂ × Bool) :=
  P.map (fun z ↦ (z.1, z.2.1, h₁ z.1))

/-- Definitional expansion of `pseudoLabelMeasureOne`. -/
lemma pseudoLabelMeasureOne_def (P : Measure (X₁ × X₂ × Bool)) (h₁ : X₁ → Bool) :
    pseudoLabelMeasureOne P h₁ = P.map (fun z ↦ (z.1, z.2.1, h₁ z.1)) :=
  rfl

/-- Pushforward along a measurable first-view classifier preserves probability measures. -/
instance instIsProbabilityMeasurePseudoLabelMeasureOne (P : Measure (X₁ × X₂ × Bool))
    [IsProbabilityMeasure P] {h₁ : X₁ → Bool} [hh₁ : Fact (Measurable h₁)] :
    IsProbabilityMeasure (pseudoLabelMeasureOne P h₁) := by
  rw [pseudoLabelMeasureOne_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_pseudoLabelMapOne hh₁.out).aemeasurable).mpr inferInstance

/-- Retraining mixture distribution $D_{\mathrm{mix}}^{(1)} = (1 - \alpha) P +
\alpha D_{\mathrm{pl}}^{(1)}$ combining true-labeled examples from $P$ with pseudo-labeled
examples from `pseudoLabelMeasureOne`. -/
noncomputable def mixtureMeasureOne (P : Measure (X₁ × X₂ × Bool)) (h₁ : X₁ → Bool) (α : ℝ) :
    Measure (X₁ × X₂ × Bool) :=
  ENNReal.ofReal (1 - α) • P + ENNReal.ofReal α • pseudoLabelMeasureOne P h₁

/-- Definitional expansion of `mixtureMeasureOne`. -/
lemma mixtureMeasureOne_def (P : Measure (X₁ × X₂ × Bool)) (h₁ : X₁ → Bool) (α : ℝ) :
    mixtureMeasureOne P h₁ α =
      ENNReal.ofReal (1 - α) • P + ENNReal.ofReal α • pseudoLabelMeasureOne P h₁ :=
  rfl

/-- For $\alpha \in [0, 1]$ and measurable $h^{(1)}$, `mixtureMeasureOne P h₁ α` is a probability
measure whenever $P$ is a probability measure. -/
theorem isProbabilityMeasure_mixtureMeasureOne (P : Measure (X₁ × X₂ × Bool))
    [IsProbabilityMeasure P] {h₁ : X₁ → Bool} (hh₁ : Measurable h₁)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    IsProbabilityMeasure (mixtureMeasureOne P h₁ α) := by
  refine ⟨?_⟩
  have : Fact (Measurable h₁) := ⟨hh₁⟩
  have hprob : IsProbabilityMeasure (pseudoLabelMeasureOne P h₁) := inferInstance
  rw [mixtureMeasureOne_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hα₁) hα₀, sub_add_cancel, ENNReal.ofReal_one]

/-- Symmetric class-conditional error rate $\eta_1 \in [0, 1]$ for a first-view classifier
$h^{(1)} : \mathcal{X}_1 \to \{0,1\}$: for each Boolean label $y$,
$P(h^{(1)}(X_1) \neq Y \land Y = y) = \eta_1 \, P(Y = y)$. -/
def HasSymmetricCondErrorOne (P : Measure (X₁ × X₂ × Bool)) (h₁ : X₁ → Bool) (η₁ : ℝ) : Prop :=
  0 ≤ η₁ ∧ η₁ ≤ 1 ∧
    ∀ y : Bool, P.real {z : X₁ × X₂ × Bool | h₁ z.1 ≠ z.2.2 ∧ z.2.2 = y} =
      η₁ * P.real {z : X₁ × X₂ × Bool | z.2.2 = y}

/-- Definitional expansion of `HasSymmetricCondErrorOne`. -/
lemma hasSymmetricCondErrorOne_def (P : Measure (X₁ × X₂ × Bool)) (h₁ : X₁ → Bool) (η₁ : ℝ) :
    HasSymmetricCondErrorOne P h₁ η₁ =
      (0 ≤ η₁ ∧ η₁ ≤ 1 ∧
        ∀ y : Bool, P.real {z : X₁ × X₂ × Bool | h₁ z.1 ≠ z.2.2 ∧ z.2.2 = y} =
          η₁ * P.real {z : X₁ × X₂ × Bool | z.2.2 = y}) :=
  rfl

/-- Characterization of `HasSymmetricCondErrorOne`. -/
@[simp, grind =]
theorem hasSymmetricCondErrorOne_iff {P : Measure (X₁ × X₂ × Bool)} {h₁ : X₁ → Bool} {η₁ : ℝ} :
    HasSymmetricCondErrorOne P h₁ η₁ ↔
      0 ≤ η₁ ∧ η₁ ≤ 1 ∧
        ∀ y : Bool, P.real {z : X₁ × X₂ × Bool | h₁ z.1 ≠ z.2.2 ∧ z.2.2 = y} =
          η₁ * P.real {z : X₁ × X₂ × Bool | z.2.2 = y} :=
  Iff.rfl

/-- Under a probability measure $P$, a measurable first-view classifier $h^{(1)}$ with symmetric
class-conditional error rate $\eta_1$ has view-1 0–1 error equal to $\eta_1$. -/
theorem viewOneError_eq_of_hasSymmetricCondErrorOne (P : Measure (X₁ × X₂ × Bool))
    [IsProbabilityMeasure P] {h₁ : X₁ → Bool} (hh₁ : Measurable h₁) {η₁ : ℝ}
    (hη : HasSymmetricCondErrorOne P h₁ η₁) :
    viewOneError P h₁ = η₁ := by
  rw [viewOneError_eq_measureReal P hh₁]
  let Etrue : Set (X₁ × X₂ × Bool) := {z | h₁ z.1 ≠ z.2.2 ∧ z.2.2 = true}
  let Efalse : Set (X₁ × X₂ × Bool) := {z | h₁ z.1 ≠ z.2.2 ∧ z.2.2 = false}
  have hunionE : {z : X₁ × X₂ × Bool | h₁ z.1 ≠ z.2.2} = Etrue ∪ Efalse := by
    ext z
    cases hz : z.2.2 <;> simp [Etrue, Efalse, hz]
  have hdisjE : Disjoint Etrue Efalse := by
    rw [Set.disjoint_left]
    intro z h1 h2
    exact Bool.noConfusion (h1.2.symm.trans h2.2)
  have hmeasEfalse : MeasurableSet Efalse :=
    (measurableSet_errorEvent (hh₁.comp measurable_fst)).inter
      (measurable_labelProj (MeasurableSet.singleton false))
  rw [hunionE, measureReal_union hdisjE hmeasEfalse]
  let Ytrue : Set (X₁ × X₂ × Bool) := {z | z.2.2 = true}
  let Yfalse : Set (X₁ × X₂ × Bool) := {z | z.2.2 = false}
  have hunionY : Ytrue ∪ Yfalse = Set.univ := by
    ext z
    cases hz : z.2.2 <;> simp [Ytrue, Yfalse, hz]
  have hdisjY : Disjoint Ytrue Yfalse := by
    rw [Set.disjoint_left]
    intro z h1 h2
    exact Bool.noConfusion (h1.symm.trans h2)
  have hsumY : P.real Ytrue + P.real Yfalse = 1 := by
    rw [← measureReal_union hdisjY (measurable_labelProj (MeasurableSet.singleton false)),
      hunionY, probReal_univ]
  have ht := (hasSymmetricCondErrorOne_iff.mp hη).2.2 true
  have hf := (hasSymmetricCondErrorOne_iff.mp hη).2.2 false
  change P.real Etrue + P.real Efalse = η₁
  rw [ht, hf, ← mul_add]
  change η₁ * (P.real Ytrue + P.real Yfalse) = η₁
  rw [hsumY, mul_one]

private lemma isProbabilityMeasure_map_swapViews (P : Measure (X₁ × X₂ × Bool))
    [IsProbabilityMeasure P] :
    IsProbabilityMeasure (P.map (swapViewsEquiv X₁ X₂)) :=
  (Measure.isProbabilityMeasure_map_iff (swapViewsEquiv X₁ X₂).measurable.aemeasurable).mpr
    inferInstance

private lemma measureReal_map_swapViews (P : Measure (X₁ × X₂ × Bool))
    (E : Set (X₂ × X₁ × Bool)) :
    (P.map (swapViewsEquiv X₁ X₂)).real E = P.real ((swapViewsEquiv X₁ X₂) ⁻¹' E) := by
  rw [Measure.real, (swapViewsEquiv X₁ X₂).map_apply E, Measure.real]

private lemma areViewsCondIndep_map_swapViews (P : Measure (X₁ × X₂ × Bool))
    (hIndep : AreViewsCondIndep P) :
    AreViewsCondIndep (P.map (swapViewsEquiv X₁ X₂)) := by
  rw [areViewsCondIndep_iff]
  intro B A hB hA y
  simp only [(swapViewsEquiv X₁ X₂).map_apply]
  have hBA : (swapViewsEquiv X₁ X₂) ⁻¹' (B ×ˢ A ×ˢ {y}) = A ×ˢ B ×ˢ {y} := by
    ext z; simp [swapViewsEquiv]; tauto
  have hUU : (swapViewsEquiv X₁ X₂) ⁻¹' ((Set.univ : Set X₂) ×ˢ (Set.univ : Set X₁) ×ˢ {y}) =
      (Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ {y} := by
    ext z; simp [swapViewsEquiv]
  have hBU : (swapViewsEquiv X₁ X₂) ⁻¹' (B ×ˢ (Set.univ : Set X₁) ×ˢ {y}) =
      (Set.univ : Set X₁) ×ˢ B ×ˢ {y} := by
    ext z; simp [swapViewsEquiv]
  have hUA : (swapViewsEquiv X₁ X₂) ⁻¹' ((Set.univ : Set X₂) ×ˢ A ×ˢ {y}) =
      A ×ˢ (Set.univ : Set X₂) ×ˢ {y} := by
    ext z; simp [swapViewsEquiv]
  rw [hBA, hUU, hBU, hUA, mul_comm (P (Set.univ ×ˢ B ×ˢ {y}))]
  exact areViewsCondIndep_iff.mp hIndep A B hA hB y

private lemma hasSymmetricCondErrorTwo_map_swapViews (P : Measure (X₁ × X₂ × Bool))
    {h₁ : X₁ → Bool} {η₁ : ℝ} (hη : HasSymmetricCondErrorOne P h₁ η₁) :
    HasSymmetricCondErrorTwo (P.map (swapViewsEquiv X₁ X₂)) h₁ η₁ := by
  rw [hasSymmetricCondErrorTwo_iff]
  rcases hasSymmetricCondErrorOne_iff.mp hη with ⟨h0, h1, hy⟩
  refine ⟨h0, h1, fun y ↦ ?_⟩
  rw [measureReal_map_swapViews, measureReal_map_swapViews]
  exact hy y

private lemma hasSymmetricCondErrorOne_map_swapViews (P : Measure (X₁ × X₂ × Bool))
    {h₂ : X₂ → Bool} {η₂ : ℝ} (hη : HasSymmetricCondErrorTwo P h₂ η₂) :
    HasSymmetricCondErrorOne (P.map (swapViewsEquiv X₁ X₂)) h₂ η₂ := by
  rw [hasSymmetricCondErrorOne_iff]
  rcases hasSymmetricCondErrorTwo_iff.mp hη with ⟨h0, h1, hy⟩
  refine ⟨h0, h1, fun y ↦ ?_⟩
  rw [measureReal_map_swapViews, measureReal_map_swapViews]
  exact hy y

private lemma viewOneError_map_swapViews (P : Measure (X₁ × X₂ × Bool)) (h₂ : X₂ → Bool) :
    viewOneError (P.map (swapViewsEquiv X₁ X₂)) h₂ = viewTwoError P h₂ := by
  simp only [viewOneError_def, viewOneRisk_def, trueRisk_def]
  rw [(swapViewsEquiv X₁ X₂).measurableEmbedding.integral_map]
  rfl

private lemma isViewOneSufficient_map_swapViews (P : Measure (X₁ × X₂ × Bool))
    {ℋ₂ : Set (X₂ → Bool)} {εSuff : ℝ} (hSuff : IsViewTwoSufficient P zeroOneLoss ℋ₂ εSuff) :
    IsViewOneSufficient (P.map (swapViewsEquiv X₁ X₂)) zeroOneLoss ℋ₂ εSuff := by
  obtain ⟨hStar, hhStar, hm, hrisk⟩ := isViewTwoSufficient_iff.mp hSuff
  refine isViewOneSufficient_iff.mpr ⟨hStar, hhStar, hm, ?_⟩
  change viewOneError (P.map (swapViewsEquiv X₁ X₂)) hStar ≤ εSuff
  rw [viewOneError_map_swapViews]
  exact hrisk

private lemma pseudoLabelMeasure_map_swapViews (P : Measure (X₁ × X₂ × Bool))
    {h₁ : X₁ → Bool} (hh₁ : Measurable h₁) :
    pseudoLabelMeasure (P.map (swapViewsEquiv X₁ X₂)) h₁ =
      (pseudoLabelMeasureOne P h₁).map (swapViewsEquiv X₁ X₂) := by
  rw [pseudoLabelMeasure_def, pseudoLabelMeasureOne_def,
    Measure.map_map (measurable_pseudoLabelMap hh₁) (swapViewsEquiv X₁ X₂).measurable,
    Measure.map_map (swapViewsEquiv X₁ X₂).measurable (measurable_pseudoLabelMapOne hh₁)]
  rfl

private lemma mixtureMeasure_map_swapViews (P : Measure (X₁ × X₂ × Bool))
    {h₁ : X₁ → Bool} (hh₁ : Measurable h₁) (α : ℝ) :
    mixtureMeasure (P.map (swapViewsEquiv X₁ X₂)) h₁ α =
      (mixtureMeasureOne P h₁ α).map (swapViewsEquiv X₁ X₂) := by
  rw [mixtureMeasure_def, mixtureMeasureOne_def, pseudoLabelMeasure_map_swapViews P hh₁,
    Measure.map_add _ _ (swapViewsEquiv X₁ X₂).measurable,
    Measure.map_smul _ (swapViewsEquiv X₁ X₂).measurable.aemeasurable,
    Measure.map_smul _ (swapViewsEquiv X₁ X₂).measurable.aemeasurable]

/-- Under a probability measure $P$, a measurable second-view classifier $h^{(2)}$ with symmetric
class-conditional error rate $\eta_2$ has view-2 0–1 error equal to $\eta_2$. -/
theorem viewTwoError_eq_of_hasSymmetricCondErrorTwo (P : Measure (X₁ × X₂ × Bool))
    [IsProbabilityMeasure P] {h₂ : X₂ → Bool} (hh₂ : Measurable h₂) {η₂ : ℝ}
    (hη : HasSymmetricCondErrorTwo P h₂ η₂) :
    viewTwoError P h₂ = η₂ := by
  have : IsProbabilityMeasure (P.map (swapViewsEquiv X₁ X₂)) :=
    isProbabilityMeasure_map_swapViews P
  rw [← viewOneError_map_swapViews P h₂]
  exact viewOneError_eq_of_hasSymmetricCondErrorOne _ hh₂
    (hasSymmetricCondErrorOne_map_swapViews P hη)

/-- **Symmetric View-2 Mixture Risk Identity**: under class-conditional independence of views given
$Y$ and symmetric class-conditional error rate $\eta_1$ for $h^{(1)}$, for $\alpha \in [0, 1]$,
`viewTwoError (mixtureMeasureOne P h₁ α) h₂ = α * η₁ + (1 - 2 * α * η₁) * viewTwoError P h₂`. -/
theorem viewTwoError_mixtureMeasureOne_eq (P : Measure (X₁ × X₂ × Bool)) [IsProbabilityMeasure P]
    (hIndep : AreViewsCondIndep P) {h₁ : X₁ → Bool} {h₂ : X₂ → Bool}
    (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) {η₁ : ℝ}
    (hη : HasSymmetricCondErrorOne P h₁ η₁) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    viewTwoError (mixtureMeasureOne P h₁ α) h₂ =
      α * η₁ + (1 - 2 * α * η₁) * viewTwoError P h₂ := by
  have : IsProbabilityMeasure (P.map (swapViewsEquiv X₁ X₂)) :=
    isProbabilityMeasure_map_swapViews P
  rw [← viewOneError_map_swapViews (mixtureMeasureOne P h₁ α) h₂,
    ← mixtureMeasure_map_swapViews P hh₁ α, ← viewOneError_map_swapViews P h₂]
  exact viewOneError_mixtureMeasure_eq (P.map (swapViewsEquiv X₁ X₂))
    (areViewsCondIndep_map_swapViews P hIndep) hh₂ hh₁
    (hasSymmetricCondErrorTwo_map_swapViews P hη) hα₀ hα₁

/-- **Symmetric View-2 Bayes-Floor Expected Error Bound** on the retraining mixture
`mixtureMeasureOne P h₁ α`: under conditional independence of views, view-2 sufficiency with
threshold $\varepsilon_{\mathrm{suff}}$, and symmetric class-conditional error $\eta_1 < 1/2$ for
$h^{(1)}$, for $\alpha \in (0, 1]$ and $N \ge 1$, the expected view-2 error of an
$\varepsilon_{\mathrm{opt}}$-ERM classifier satisfies
$$\mathbb{E}[\mathrm{viewTwoError}(P, h_{\mathrm{retrain}}(S))] \le \varepsilon_{\mathrm{suff}} +
\frac{4\sqrt{2(d_2 \ln(N + 1) + \ln 2)/N} + \epsilon_{\mathrm{opt}}}{1 - 2\alpha\eta_1}.$$ -/
theorem cotraining_one_step_expected_error_two_le (P : Measure (X₁ × X₂ × Bool))
    [IsProbabilityMeasure P] (hIndep : AreViewsCondIndep P)
    {ℋ₂ : Set (X₂ → Bool)} (hcount : ℋ₂.Countable) (hmeas : ∀ h₂ ∈ ℋ₂, Measurable h₂)
    {d₂ : ℕ} (hvc : HasVCDimLe (viewTwoSubsets ℋ₂) d₂)
    {εSuff : ℝ} (hSuff : IsViewTwoSufficient P zeroOneLoss ℋ₂ εSuff)
    {h₁ : X₁ → Bool} (hh₁ : Measurable h₁) {η₁ : ℝ}
    (hη : HasSymmetricCondErrorOne P h₁ η₁) (hη_lt : η₁ < 1 / 2)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {N : ℕ} (hN : 1 ≤ N)
    {εOpt : ℝ} (hεOpt : 0 ≤ εOpt)
    (hRetrain : (Fin N → X₁ × X₂ × Bool) → (X₂ → Bool)) (hhRetrain : ∀ S, hRetrain S ∈ ℋ₂)
    (hint : Integrable (fun S ↦ viewTwoError P (hRetrain S))
      (Measure.pi fun _ : Fin N ↦ mixtureMeasureOne P h₁ α))
    (herm : ∀ S, ∀ h₂ ∈ ℋ₂, empiricalError S (fun u ↦ hRetrain S u.2) ≤
      empiricalError S (fun u ↦ h₂ u.2) + εOpt) :
    ∫ S : Fin N → X₁ × X₂ × Bool, viewTwoError P (hRetrain S)
        ∂(Measure.pi fun _ : Fin N ↦ mixtureMeasureOne P h₁ α) ≤
      εSuff + (4 * √(2 * ((d₂ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt) /
        (1 - 2 * α * η₁) := by
  let e := swapViewsEquiv X₁ X₂
  let E : (Fin N → X₁ × X₂ × Bool) ≃ᵐ (Fin N → X₂ × X₁ × Bool) :=
    MeasurableEquiv.piCongrRight fun _ ↦ e
  have : IsProbabilityMeasure (P.map e) := isProbabilityMeasure_map_swapViews P
  have : IsProbabilityMeasure (mixtureMeasureOne P h₁ α) :=
    isProbabilityMeasure_mixtureMeasureOne P hh₁ hα₀.le hα₁
  have : IsProbabilityMeasure ((mixtureMeasureOne P h₁ α).map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  let hRetrain' : (Fin N → X₂ × X₁ × Bool) → (X₂ → Bool) := fun S' ↦ hRetrain (E.symm S')
  have hpi : (Measure.pi fun _ : Fin N ↦ mixtureMeasure (P.map e) h₁ α) =
      (Measure.pi fun _ : Fin N ↦ mixtureMeasureOne P h₁ α).map E := by
    have hfun : (fun _ : Fin N ↦ mixtureMeasure (P.map e) h₁ α) =
        fun _ : Fin N ↦ (mixtureMeasureOne P h₁ α).map e :=
      funext fun _ ↦ mixtureMeasure_map_swapViews P hh₁ α
    rw [hfun]
    exact (Measure.pi_map_pi fun _ ↦ e.measurable.aemeasurable).symm
  have hint' : Integrable (fun S' ↦ viewOneError (P.map e) (hRetrain' S'))
      (Measure.pi fun _ : Fin N ↦ mixtureMeasure (P.map e) h₁ α) := by
    rw [hpi, E.measurableEmbedding.integrable_map_iff]
    refine hint.congr (ae_of_all _ fun S ↦ ?_)
    change viewTwoError P (hRetrain S) = viewOneError (P.map e) (hRetrain (E.symm (E S)))
    rw [E.symm_apply_apply, viewOneError_map_swapViews]
  have hint_eq : ∫ S', viewOneError (P.map e) (hRetrain' S')
        ∂(Measure.pi fun _ : Fin N ↦ mixtureMeasure (P.map e) h₁ α) =
      ∫ S, viewTwoError P (hRetrain S)
        ∂(Measure.pi fun _ : Fin N ↦ mixtureMeasureOne P h₁ α) := by
    rw [hpi, E.measurableEmbedding.integral_map]
    refine integral_congr_ae (ae_of_all _ fun S ↦ ?_)
    change viewOneError (P.map e) (hRetrain (E.symm (E S))) = viewTwoError P (hRetrain S)
    rw [E.symm_apply_apply, viewOneError_map_swapViews]
  rw [← hint_eq]
  exact cotraining_one_step_expected_error_le (P.map e) (areViewsCondIndep_map_swapViews P hIndep)
    hcount hmeas hvc (isViewOneSufficient_map_swapViews P hSuff) hh₁
    (hasSymmetricCondErrorTwo_map_swapViews P hη) hη_lt hα₀ hα₁ hN hεOpt hRetrain'
    (fun S' ↦ hhRetrain (E.symm S')) hint' (fun S' h₂ hh₂ ↦ herm (E.symm S') h₂ hh₂)

end ViewTwoRetraining

end Papers.arxiv_2510_07509
