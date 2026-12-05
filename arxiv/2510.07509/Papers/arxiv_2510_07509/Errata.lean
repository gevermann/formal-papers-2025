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

public import Papers.arxiv_2510_07509.Generalization

import Mathlib.Tactic

/-!
# Source Counterexamples (`arXiv:2510.07509v1`)

Machine-checked counterexamples on genuine `Bool × Bool × Bool` probability distributions and
real-valued parameters demonstrating why each repair documented in
`Papers/arxiv-2510.07509/README.md` (`## Formalization Notes`) is mathematically necessary for the
claims in `templateArxiv.tex`.

## Main declarations

- `Papers.«arxiv-2510.07509».erratum_lem1_algebra_strict_lt`: refutes the algebraic equality
  $(1 - \alpha)\epsilon^{(1)} + \alpha\epsilon^{(2)} + \frac{\alpha}{2}(\epsilon^{(1)} -
  \epsilon^{(2)}) = \epsilon^{(1)}$ on line 575 of `templateArxiv.tex` whenever $\alpha > 0$ and
  $\epsilon^{(2)} < \epsilon^{(1)}$.
- `Papers.«arxiv-2510.07509».erratum_lem1_mixture_error_counterexample`: exhibits a genuine
  conditionally independent distribution $P$ on `Bool × Bool × Bool` satisfying Assumptions 3.1
  and 3.2(ii) ($\epsilon^{(1)} = 1/3$, $\eta_2 = \epsilon^{(2)} = 1/4$, $\alpha = 1/2$) where the
  exact retraining mixture error $R_{0\text{–}1}(D_{\mathrm{mix}}, h^{(1)}) = 3/8$ strictly
  exceeds the paper's bound $(1 - \alpha)\epsilon^{(1)} + \alpha\epsilon^{(2)} = 7/24$ (lines 246
  and 561).
- `Papers.«arxiv-2510.07509».erratum_lem1_asymmetric_cond_error_counterexample`: exhibits a genuine
  conditionally independent distribution $P$ on `Bool × Bool × Bool` with $\epsilon^{(1)} = 1/4$,
  $\epsilon^{(2)} = 1/5 < \min(\epsilon^{(1)}, 1/2)$, and asymmetric class-conditional second-view
  error ($\eta_2(\mathrm{true}) = 0 \ne 3/5 = \eta_2(\mathrm{false})$), where at $\alpha = 3/4$ the
  unique Bayes-optimal view-1 classifier on $D_{\mathrm{mix}}$ is $\mathrm{const}\;\mathrm{true}$,
  worsening the true view-1 error from $1/4$ to $1/3$ (lines 238–247).
- `Papers.«arxiv-2510.07509».erratum_theo1_algebra_strict_gt`,
  `Papers.«arxiv-2510.07509».erratum_theo1_strict_decrease_counterexample`: refutes the algebraic
  step $(1 - \alpha)\epsilon_{\max}^{(k)} + \alpha\epsilon_{\max}^{(k)} + c_{\min} =
  \lambda\epsilon_{\max}^{(k)} + c_{\min}$ ($\lambda = 1 - \alpha$, lines 595–599) and the
  unconditional strict decrease $\lambda\max_i \epsilon^{(i,k)} + c_{\min} < \max_i
  \epsilon^{(i,k)}$ (line 266) when $c_{\min} \ge (1 - \lambda)\max_i \epsilon^{(i,k)}$.
- `Papers.«arxiv-2510.07509».erratum_theo2_sample_ratio_counterexample`,
  `Papers.«arxiv-2510.07509».erratum_theo2_coupling_counterexample`: demonstrates (a) that
  $1/\sqrt{N_U} \le C_2/\sqrt{N_L + N_U}$ (line 645) fails for any universal constant $C_2 > 0$
  when $N_U < N_L$, and (b) that for any positive universal constants $C_1, C_2, c_\Gamma > 0$,
  subtracting $\Gamma$ directly from the labeled empirical risk bound without the consensus
  surplus condition refutes the $1 - \delta$ PAC guarantee of literal Theorem 3.7 and makes the
  right-hand side strictly negative on a sample event $S_0$ of probability $> \delta$ while the
  true error $R_{0\text{–}1}(P, h_\theta) > 0$.

## Source correspondence

- `templateArxiv.tex`, Lemma 3.4 (`\label{lem1}`, lines 237–249
  and 554–579), Theorem 3.5 (`\label{theo1}`, lines 253–269 and 582–610), and Theorem 3.7
  (`\label{theo2}`, lines 317–325 and 636–650).

## Source notes

See `Papers/arxiv-2510.07509/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2510_07509

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal

private lemma measureReal_slice_left (P : Measure (Bool × Bool × Bool))
    (hP_fin : ∀ S : Set (Bool × Bool × Bool), P S ≠ ⊤) (a y : Bool) :
    P.real ({a} ×ˢ Set.univ ×ˢ {y}) = P.real {(a, false, y)} + P.real {(a, true, y)} := by
  have hunion : ({a} ×ˢ Set.univ ×ˢ {y} : Set (Bool × Bool × Bool)) =
      {(a, false, y)} ∪ {(a, true, y)} := by
    ext ⟨x₁, x₂, x₃⟩
    cases x₂ <;> simp
  have hdisj : Disjoint ({(a, false, y)} : Set (Bool × Bool × Bool)) {(a, true, y)} := by
    simp
  rw [hunion, measureReal_union' hdisj MeasurableSet.of_discrete (hP_fin _) (hP_fin _)]

private lemma measureReal_slice_right (P : Measure (Bool × Bool × Bool))
    (hP_fin : ∀ S : Set (Bool × Bool × Bool), P S ≠ ⊤) (b y : Bool) :
    P.real (Set.univ ×ˢ {b} ×ˢ {y}) = P.real {(false, b, y)} + P.real {(true, b, y)} := by
  have hunion : (Set.univ ×ˢ {b} ×ˢ {y} : Set (Bool × Bool × Bool)) =
      {(false, b, y)} ∪ {(true, b, y)} := by
    ext ⟨x₁, x₂, x₃⟩
    cases x₁ <;> simp
  have hdisj : Disjoint ({(false, b, y)} : Set (Bool × Bool × Bool)) {(true, b, y)} := by
    simp
  rw [hunion, measureReal_union' hdisj MeasurableSet.of_discrete (hP_fin _) (hP_fin _)]

private lemma measureReal_slice_univ (P : Measure (Bool × Bool × Bool))
    (hP_fin : ∀ S : Set (Bool × Bool × Bool), P S ≠ ⊤) (y : Bool) :
    P.real (Set.univ ×ˢ Set.univ ×ˢ {y}) =
      P.real {(false, false, y)} + P.real {(false, true, y)} +
        (P.real {(true, false, y)} + P.real {(true, true, y)}) := by
  have hunion : (Set.univ ×ˢ Set.univ ×ˢ {y} : Set (Bool × Bool × Bool)) =
      ({false} ×ˢ Set.univ ×ˢ {y}) ∪ ({true} ×ˢ Set.univ ×ˢ {y}) := by
    ext ⟨x₁, x₂, x₃⟩
    cases x₁ <;> simp
  have hdisj : Disjoint ({false} ×ˢ Set.univ ×ˢ {y} : Set (Bool × Bool × Bool))
      ({true} ×ˢ Set.univ ×ˢ {y}) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    exact Bool.false_ne_true (h1.1.symm.trans h2.1)
  rw [hunion, measureReal_union' hdisj MeasurableSet.of_discrete (hP_fin _) (hP_fin _),
    measureReal_slice_left P hP_fin false y, measureReal_slice_left P hP_fin true y]

private lemma areViewsCondIndep_of_bool_singletons (P : Measure (Bool × Bool × Bool))
    (hP_fin : ∀ S : Set (Bool × Bool × Bool), P S ≠ ⊤)
    (h : ∀ y : Bool,
      P.real {(false, false, y)} * P.real {(true, true, y)} =
        P.real {(false, true, y)} * P.real {(true, false, y)}) :
    AreViewsCondIndep P := by
  intro A B _ _ y
  rw [← ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (hP_fin _) (hP_fin _))
    (ENNReal.mul_ne_top (hP_fin _) (hP_fin _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  change P.real (A ×ˢ B ×ˢ {y}) * P.real (Set.univ ×ˢ Set.univ ×ˢ {y}) =
    P.real (A ×ˢ Set.univ ×ˢ {y}) * P.real (Set.univ ×ˢ B ×ˢ {y})
  by_cases hA0 : false ∈ A <;> by_cases hA1 : true ∈ A
  · have hA : A = Set.univ := by ext x; cases x <;> simp [hA0, hA1]
    rw [hA, mul_comm]
  · have hA : A = {false} := by ext x; cases x <;> simp [hA0, hA1]
    by_cases hB0 : false ∈ B <;> by_cases hB1 : true ∈ B
    · have hB : B = Set.univ := by ext x; cases x <;> simp [hB0, hB1]
      rw [hB]
    · have hB : B = {false} := by ext x; cases x <;> simp [hB0, hB1]
      have hsing : ({false} ×ˢ {false} ×ˢ {y} : Set (Bool × Bool × Bool)) =
          {(false, false, y)} := by
        ext ⟨x₁, x₂, x₃⟩; simp
      rw [hA, hB, hsing, measureReal_slice_univ P hP_fin y,
        measureReal_slice_left P hP_fin false y, measureReal_slice_right P hP_fin false y]
      linear_combination h y
    · have hB : B = {true} := by ext x; cases x <;> simp [hB0, hB1]
      have hsing : ({false} ×ˢ {true} ×ˢ {y} : Set (Bool × Bool × Bool)) =
          {(false, true, y)} := by
        ext ⟨x₁, x₂, x₃⟩; simp
      rw [hA, hB, hsing, measureReal_slice_univ P hP_fin y,
        measureReal_slice_left P hP_fin false y, measureReal_slice_right P hP_fin true y]
      linear_combination -h y
    · have hB : B = ∅ := by ext x; cases x <;> simp [hB0, hB1]
      simp [hB]
  · have hA : A = {true} := by ext x; cases x <;> simp [hA0, hA1]
    by_cases hB0 : false ∈ B <;> by_cases hB1 : true ∈ B
    · have hB : B = Set.univ := by ext x; cases x <;> simp [hB0, hB1]
      rw [hB]
    · have hB : B = {false} := by ext x; cases x <;> simp [hB0, hB1]
      have hsing : ({true} ×ˢ {false} ×ˢ {y} : Set (Bool × Bool × Bool)) =
          {(true, false, y)} := by
        ext ⟨x₁, x₂, x₃⟩; simp
      rw [hA, hB, hsing, measureReal_slice_univ P hP_fin y,
        measureReal_slice_left P hP_fin true y, measureReal_slice_right P hP_fin false y]
      linear_combination -h y
    · have hB : B = {true} := by ext x; cases x <;> simp [hB0, hB1]
      have hsing : ({true} ×ˢ {true} ×ˢ {y} : Set (Bool × Bool × Bool)) =
          {(true, true, y)} := by
        ext ⟨x₁, x₂, x₃⟩; simp
      rw [hA, hB, hsing, measureReal_slice_univ P hP_fin y,
        measureReal_slice_left P hP_fin true y, measureReal_slice_right P hP_fin true y]
      linear_combination h y
    · have hB : B = ∅ := by ext x; cases x <;> simp [hB0, hB1]
      simp [hB]
  · have hA : A = ∅ := by ext x; cases x <;> simp [hA0, hA1]
    simp [hA]

/-! ### 1. Errata in Lemma 3.4 (`\label{lem1}`, lines 246, 561, 575) -/

section Lemma34Errata

/-- **Erratum 1a (Proof of Lemma 3.4, line 575)**: for $\alpha > 0$ and $\epsilon^{(2)} <
\epsilon^{(1)}$, the expression $(1 - \alpha)\epsilon^{(1)} + \alpha\epsilon^{(2)} +
\frac{\alpha}{2}(\epsilon^{(1)} - \epsilon^{(2)})$ equals $(1 - \frac{\alpha}{2})\epsilon^{(1)} +
\frac{\alpha}{2}\epsilon^{(2)}$, which is strictly less than $\epsilon^{(1)}$ rather than equal
to $\epsilon^{(1)}$. -/
theorem erratum_lem1_algebra_strict_lt {α ε₁ ε₂ : ℝ} (hα : 0 < α) (hε : ε₂ < ε₁) :
    (1 - α) * ε₁ + α * ε₂ + (α / 2) * (ε₁ - ε₂) = (1 - α / 2) * ε₁ + (α / 2) * ε₂ ∧
      (1 - α) * ε₁ + α * ε₂ + (α / 2) * (ε₁ - ε₂) < ε₁ := by
  have hgap : 0 < (α / 2) * (ε₁ - ε₂) := mul_pos (half_pos hα) (sub_pos.mpr hε)
  refine ⟨by ring, by linarith⟩

/-- **Erratum 1b (Lemma 3.4 statement & proof, lines 246–247 and 559–561)**: on a genuine
conditionally independent distribution $P$ over `Bool × Bool × Bool` satisfying Assumptions 3.1
and 3.2(ii) with $\epsilon^{(1)} = 1/3$, $\eta_2 = \epsilon^{(2)} = 1/4$, and $\alpha = 1/2$,
the true view-1 error on the retraining mixture $D_{\mathrm{mix}} = (1 - \alpha) P + \alpha
D_{\mathrm{pl}}$ (and the minimum error over $\mathcal{H}_1 = \{\mathrm{id}\}$) equals $3/8$,
strictly exceeding $(1 - \alpha)\epsilon^{(1)} + \alpha\epsilon^{(2)} = 7/24$. -/
theorem erratum_lem1_mixture_error_counterexample :
    ∃ (P : Measure (Bool × Bool × Bool)),
      IsProbabilityMeasure P ∧
      AreViewsCondIndep P ∧
      IsMultiViewSufficient P zeroOneLoss {id} {id} (1 / 3) ∧
      HasSymmetricCondErrorTwo P id (1 / 4) ∧
      viewOneError P id = 1 / 3 ∧
      viewTwoError P id = 1 / 4 ∧
      (1 - (1 / 2 : ℝ)) * viewOneError P id + (1 / 2 : ℝ) * viewTwoError P id = 7 / 24 ∧
      viewOneError (mixtureMeasure P id (1 / 2)) id = 3 / 8 ∧
      (1 - (1 / 2 : ℝ)) * viewOneError P id + (1 / 2 : ℝ) * viewTwoError P id <
        viewOneError (mixtureMeasure P id (1 / 2)) id ∧
      ∀ h : Bool → Bool,
        (1 - (1 / 2 : ℝ)) * viewOneError P id + (1 / 2 : ℝ) * viewTwoError P id <
          viewOneError (mixtureMeasure P id (1 / 2)) h := by
  -- Conditional on Y = true (prob 1/2): view 1 errs w.p. 1/3, view 2 errs w.p. 1/4, independently.
  -- Conditional on Y = false (prob 1/2): view 1 errs w.p. 1/3, view 2 errs w.p. 1/4, independently.
  let P : Measure (Bool × Bool × Bool) :=
    (1 / 4 : ℝ≥0∞) • Measure.dirac (true, true, true) +
    (1 / 12 : ℝ≥0∞) • Measure.dirac (true, false, true) +
    (1 / 8 : ℝ≥0∞) • Measure.dirac (false, true, true) +
    (1 / 24 : ℝ≥0∞) • Measure.dirac (false, false, true) +
    (1 / 4 : ℝ≥0∞) • Measure.dirac (false, false, false) +
    (1 / 12 : ℝ≥0∞) • Measure.dirac (false, true, false) +
    (1 / 8 : ℝ≥0∞) • Measure.dirac (true, false, false) +
    (1 / 24 : ℝ≥0∞) • Measure.dirac (true, true, false)
  have hP_univ : P Set.univ ≠ ⊤ := by
    simp [P]
  have hP_fin : ∀ S : Set (Bool × Bool × Bool), P S ≠ ⊤ := fun S ↦
    ne_top_of_le_ne_top hP_univ (measure_mono (Set.subset_univ S))
  have hprob : IsProbabilityMeasure P := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (hP_fin _) ENNReal.one_ne_top]
    simp [P, ENNReal.toReal_add, ENNReal.toReal_inv]
    norm_num⟩
  have hindep : AreViewsCondIndep P :=
    areViewsCondIndep_of_bool_singletons P hP_fin fun y ↦ by
      cases y <;> (simp [P, Measure.real, ENNReal.toReal_inv]; norm_num)
  have herr1 : viewOneError P id = 1 / 3 := by
    rw [viewOneError_eq_measureReal P Measurable.of_discrete, Measure.real]
    simp [P, ENNReal.toReal_add, ENNReal.toReal_inv]
    norm_num
  have herr2 : viewTwoError P id = 1 / 4 := by
    rw [viewTwoError_eq_measureReal P Measurable.of_discrete, Measure.real]
    simp [P, ENNReal.toReal_add, ENNReal.toReal_inv]
    norm_num
  have hsuff : IsMultiViewSufficient P zeroOneLoss {id} {id} (1 / 3) := by
    refine ⟨⟨id, Set.mem_singleton id, Measurable.of_discrete, ?_⟩,
      ⟨id, Set.mem_singleton id, Measurable.of_discrete, ?_⟩⟩
    · rw [← viewOneError_def, herr1]
    · rw [← viewTwoError_def, herr2]; norm_num
  have hsym : HasSymmetricCondErrorTwo P id (1 / 4) := by
    refine ⟨by norm_num, by norm_num, fun y ↦ ?_⟩
    cases y <;>
      (simp [P, Measure.real, ENNReal.toReal_add, ENNReal.toReal_inv]
       norm_num)
  have hmix : viewOneError (mixtureMeasure P id (1 / 2)) id = 3 / 8 := by
    rw [viewOneError_mixtureMeasure_eq P hindep Measurable.of_discrete Measurable.of_discrete
      hsym (by norm_num) (by norm_num), herr1]
    norm_num
  have hall : ∀ h : Bool → Bool,
      (1 - (1 / 2 : ℝ)) * viewOneError P id + (1 / 2 : ℝ) * viewTwoError P id <
        viewOneError (mixtureMeasure P id (1 / 2)) h := by
    intro h
    rw [viewOneError_mixtureMeasure_eq P hindep Measurable.of_discrete Measurable.of_discrete
      hsym (by norm_num) (by norm_num), herr1, herr2]
    have hge : 1 / 3 ≤ viewOneError P h := by
      rw [viewOneError_eq_measureReal P Measurable.of_discrete, Measure.real]
      cases ht : h true <;> cases hf : h false <;>
        (simp [P, ht, hf, ENNReal.toReal_add, ENNReal.toReal_inv]; norm_num)
    linarith
  refine ⟨P, hprob, hindep, hsuff, hsym, herr1, herr2, ?_, hmix, ?_, hall⟩
  · rw [herr1, herr2]; norm_num
  · rw [herr1, herr2, hmix]; norm_num

/-- **Erratum 1c (Lemma 3.4, necessity of class-conditional symmetry, lines 238–241)**: without
symmetric class-conditional second-view error (`HasSymmetricCondErrorTwo`), conditional
independence, view-1 sufficiency, and $\epsilon^{(2)} = 1/5 < \min(\epsilon^{(1)}, 1/2) = 1/4$
do not prevent retraining on $D_{\mathrm{mix}} = (1 - \alpha) P + \alpha D_{\mathrm{pl}}$ from
worsening the view-1 error. With $P(Y = \mathrm{true}) = 2/3$, $P(Y = \mathrm{false}) = 1/3$,
$\eta_2(\mathrm{true}) = 0$, $\eta_2(\mathrm{false}) = 3/5$, and $\alpha = 3/4$, the unique
Bayes-optimal view-1 classifier on $D_{\mathrm{mix}}$ is `fun _ ↦ true`, whose true error is
$1/3 > 1/4 = R_{0\text{–}1}(P, \mathrm{id})$. -/
theorem erratum_lem1_asymmetric_cond_error_counterexample :
    ∃ (P : Measure (Bool × Bool × Bool)),
      IsProbabilityMeasure P ∧
      AreViewsCondIndep P ∧
      IsViewOneSufficient P zeroOneLoss Set.univ (1 / 4) ∧
      viewOneError P id = 1 / 4 ∧
      viewTwoError P id = 1 / 5 ∧
      viewTwoError P id < min (viewOneError P id) (1 / 2) ∧
      (¬ ∃ η₂, HasSymmetricCondErrorTwo P id η₂) ∧
      (∀ h : Bool → Bool, h ≠ (fun _ ↦ true) →
        viewOneError (mixtureMeasure P id (3 / 4)) (fun _ ↦ true) <
          viewOneError (mixtureMeasure P id (3 / 4)) h) ∧
      viewOneError P (fun _ ↦ true) = 1 / 3 ∧
      viewOneError P id < viewOneError P (fun _ ↦ true) := by
  let P : Measure (Bool × Bool × Bool) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (true, true, true) +
    (1 / 6 : ℝ≥0∞) • Measure.dirac (false, true, true) +
    (1 / 20 : ℝ≥0∞) • Measure.dirac (true, true, false) +
    (1 / 30 : ℝ≥0∞) • Measure.dirac (true, false, false) +
    (3 / 20 : ℝ≥0∞) • Measure.dirac (false, true, false) +
    (1 / 10 : ℝ≥0∞) • Measure.dirac (false, false, false)
  have hP_univ : P Set.univ ≠ ⊤ := by
    simp [P, ENNReal.div_ne_top]
  have hP_fin : ∀ S : Set (Bool × Bool × Bool), P S ≠ ⊤ := fun S ↦
    ne_top_of_le_ne_top hP_univ (measure_mono (Set.subset_univ S))
  have hprob : IsProbabilityMeasure P := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (hP_fin _) ENNReal.one_ne_top]
    simp [P, ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.div_ne_top]
    norm_num⟩
  have hindep : AreViewsCondIndep P :=
    areViewsCondIndep_of_bool_singletons P hP_fin fun y ↦ by
      cases y
      · simp [P, Measure.real, ENNReal.toReal_div, ENNReal.toReal_inv]
        norm_num
      · simp [P, Measure.real]
  have herr1 : viewOneError P id = 1 / 4 := by
    rw [viewOneError_eq_measureReal P Measurable.of_discrete, Measure.real]
    simp [P, ENNReal.toReal_add, ENNReal.toReal_inv]
    norm_num
  have herr2 : viewTwoError P id = 1 / 5 := by
    rw [viewTwoError_eq_measureReal P Measurable.of_discrete, Measure.real]
    simp [P, ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.div_ne_top]
    norm_num
  have hsuff : IsViewOneSufficient P zeroOneLoss Set.univ (1 / 4) := by
    refine ⟨id, Set.mem_univ id, Measurable.of_discrete, ?_⟩
    rw [← viewOneError_def, herr1]
  have hlt_min : viewTwoError P id < min (viewOneError P id) (1 / 2) := by
    rw [herr1, herr2]
    norm_num
  have hno_sym : ¬ ∃ η₂, HasSymmetricCondErrorTwo P id η₂ := by
    rintro ⟨η₂, hη⟩
    have hT := (hasSymmetricCondErrorTwo_iff.mp hη).2.2 true
    have hF := (hasSymmetricCondErrorTwo_iff.mp hη).2.2 false
    have hT0 : 0 = η₂ * (2⁻¹ + 6⁻¹ : ℝ≥0∞).toReal := by
      simpa [P, Measure.real] using hT
    have hF0 : (20⁻¹ + 3 / 20 : ℝ≥0∞).toReal =
        η₂ * (20⁻¹ + 30⁻¹ + 3 / 20 + 10⁻¹ : ℝ≥0∞).toReal := by
      simpa [P, Measure.real] using hF
    rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_inv, ENNReal.toReal_inv] at hT0
    norm_num at hT0
    have hη0 : η₂ = 0 := by linarith
    rw [hη0, zero_mul, ENNReal.toReal_add (by simp) (ENNReal.div_ne_top (by simp) (by simp)),
      ENNReal.toReal_inv, ENNReal.toReal_div] at hF0
    norm_num at hF0
  have hconst_err : viewOneError P (fun _ ↦ true) = 1 / 3 := by
    rw [viewOneError_eq_measureReal P Measurable.of_discrete, Measure.real]
    simp [P, ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.div_ne_top]
    norm_num
  have hmix_true : viewOneError (mixtureMeasure P id (3 / 4)) (fun _ ↦ true) = 11 / 60 := by
    rw [viewOneError_mixtureMeasure_decomp P Measurable.of_discrete Measurable.of_discrete
      (by norm_num) (by norm_num),
      viewOneError_eq_measureReal P Measurable.of_discrete,
      disagreementRate_eq_measureReal P Measurable.of_discrete Measurable.of_discrete,
      Measure.real, Measure.real]
    simp [P, ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.div_ne_top]
    norm_num
  have hbayes : ∀ h : Bool → Bool, h ≠ (fun _ ↦ true) →
      viewOneError (mixtureMeasure P id (3 / 4)) (fun _ ↦ true) <
        viewOneError (mixtureMeasure P id (3 / 4)) h := by
    intro h hh
    rw [hmix_true, viewOneError_mixtureMeasure_decomp P Measurable.of_discrete
      Measurable.of_discrete (by norm_num) (by norm_num),
      viewOneError_eq_measureReal P Measurable.of_discrete,
      disagreementRate_eq_measureReal P Measurable.of_discrete Measurable.of_discrete,
      Measure.real, Measure.real]
    cases ht : h true <;> cases hf : h false
    · simp [P, ht, hf, ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_inv,
        ENNReal.div_ne_top]
      norm_num
    · simp [P, ht, hf, ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_inv,
        ENNReal.div_ne_top]
      norm_num
    · simp [P, ht, hf, ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_inv,
        ENNReal.div_ne_top]
      norm_num
    · exact absurd (funext fun b ↦ by cases b <;> assumption) hh
  refine ⟨P, hprob, hindep, hsuff, herr1, herr2, hlt_min, hno_sym, hbayes, hconst_err, ?_⟩
  rw [herr1, hconst_err]
  norm_num

end Lemma34Errata

/-! ### 2. Errata in Theorem 3.5 (`\label{theo1}`, lines 266 and 595) -/

section Theorem35Errata

/-- **Erratum 2a (Proof of Theorem 3.5, lines 595–599)**: for $\alpha = 1/2$, $\lambda = 1 - \alpha
= 1/2$, $c_{\min} = 0$, and $\epsilon^{(1,k)} = \epsilon^{(2,k)} = 1/4$, the cross-view convex
bound $(1 - \alpha)\epsilon^{(1,k)} + \alpha\epsilon^{(2,k)} + c_{\min} = 1/4$ strictly exceeds
$\lambda\max(\epsilon^{(1,k)}, \epsilon^{(2,k)}) + c_{\min} = 1/8$. -/
theorem erratum_theo1_algebra_strict_gt :
    let α : ℝ := 1 / 2
    let lam : ℝ := 1 - α
    let e₁ : ℝ := 1 / 4
    let e₂ : ℝ := 1 / 4
    let cMin : ℝ := 0
    lam * max e₁ e₂ + cMin < (1 - α) * e₁ + α * e₂ + cMin := by
  norm_num

/-- **Erratum 2b (Theorem 3.5 statement, line 266)**: without the threshold condition
$c_{\min} < (1 - \lambda)\max_{i=1,2}\epsilon^{(i,k)}$ from line 603, strict decrease
$\lambda\max_{i=1,2}\epsilon^{(i,k)} + c_{\min} < \max_{i=1,2}\epsilon^{(i,k)}$ fails
(for $\lambda = 1/2$, $\max_i \epsilon^{(i,k)} = 1/4$, $c_{\min} = 1/4 \ge 0$, the left-hand side
equals $3/8 > 1/4$). -/
theorem erratum_theo1_strict_decrease_counterexample :
    let lam : ℝ := 1 / 2
    let e₁ : ℝ := 1 / 4
    let e₂ : ℝ := 1 / 8
    let cMin : ℝ := 1 / 4
    0 < lam ∧ lam < 1 ∧ 0 ≤ cMin ∧
      ¬ (lam * max e₁ e₂ + cMin < max e₁ e₂) := by
  norm_num

end Theorem35Errata

/-! ### 3. Errata in Theorem 3.7 (`\label{theo2}`, lines 320–323, 643, 645) -/

section Theorem37Errata

/-- **Erratum 3a (Proof of Theorem 3.7, line 645)**: no universal constant $C_2 > 0$ satisfies
$1/\sqrt{N_U} \le C_2/\sqrt{N_L + N_U}$ across all $N_L, N_U \ge 1$; taking $N_U = 1$ and
$N_L = \lceil C_2^2 \rceil + 1$ yields $C_2/\sqrt{N_L + 1} < 1 = 1/\sqrt{1}$. -/
theorem erratum_theo2_sample_ratio_counterexample (C₂ : ℝ) (hC₂ : 0 < C₂) :
    ∃ N_L N_U : ℕ, 1 ≤ N_L ∧ 1 ≤ N_U ∧
      C₂ / √((N_L : ℝ) + (N_U : ℝ)) < 1 / √(N_U : ℝ) := by
  refine ⟨Nat.ceil (C₂ ^ 2) + 1, 1, by omega, le_rfl, ?_⟩
  have hceil : C₂ ^ 2 ≤ (Nat.ceil (C₂ ^ 2) : ℝ) := Nat.le_ceil _
  have hgt : C₂ ^ 2 < ((Nat.ceil (C₂ ^ 2) + 1 : ℕ) : ℝ) + (1 : ℕ) := by
    push_cast
    linarith
  have hsqrt_gt : C₂ < √(((Nat.ceil (C₂ ^ 2) + 1 : ℕ) : ℝ) + (1 : ℕ)) := by
    calc C₂ = √(C₂ ^ 2) := (Real.sqrt_sq hC₂.le).symm
      _ < √(((Nat.ceil (C₂ ^ 2) + 1 : ℕ) : ℝ) + (1 : ℕ)) :=
          Real.sqrt_lt_sqrt (sq_nonneg C₂) hgt
  have hpos : 0 < √(((Nat.ceil (C₂ ^ 2) + 1 : ℕ) : ℝ) + (1 : ℕ)) := lt_trans hC₂ hsqrt_gt
  rw [Nat.cast_one] at hpos hsqrt_gt ⊢
  rw [Real.sqrt_one, div_one]
  exact (div_lt_one hpos).mpr hsqrt_gt

/-- **Erratum 3b (Theorem 3.7, lines 317–325 & Eq. (12), line 643)**: for any positive universal
constants $C_1, C_2, c_\Gamma > 0$, subtracting $\Gamma > 0$ directly from the supervised
empirical risk bound without the consensus surplus condition refutes the $1 - \delta$ PAC
guarantee of literal Theorem 3.7: there exist $P$, $\mathcal{H}$, $\mathcal{H}_1$,
$\mathcal{H}_2$, $N_L = N_U \ge 16$, and $\delta = 1/2$ satisfying all stated assumptions
(`IsMultiViewSufficient` with $\varepsilon_{\mathrm{suff}} = 1/100$, `AreViewsCondIndep`,
`HasBoundedVCDim ℋ 1`), yet no measurable event $E$ of probability at least $1 - \delta$
satisfies $R_{0\text{–}1}(P, h_\theta) \le \mathrm{generalizationBoundRHS}$ across $E$;
moreover, for every $h_\theta \in \mathcal{H}$, the all-true sample $S_0$ satisfies
$\delta < P^{\otimes N_L}(\{S_0\})$ with $\hat{R}_{N_L}(S_0, h_\theta) = 0 <
R_{0\text{–}1}(P, h_\theta)$ and `generalizationBoundRHS < 0`. -/
theorem erratum_theo2_coupling_counterexample
    (C₁ C₂ cΓ : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hcΓ : 0 < cΓ) :
    ∃ (P : Measure (Bool × Bool × Bool))
      (ℋ : Set (Bool × Bool → Bool)) (ℋ₁ : Set (Bool → Bool)) (ℋ₂ : Set (Bool → Bool))
      (N_L N_U : ℕ) (δ : ℝ),
      IsProbabilityMeasure P ∧
      AreViewsCondIndep P ∧
      IsMultiViewSufficient P zeroOneLoss ℋ₁ ℋ₂ (1 / 100) ∧
      HasBoundedVCDim ℋ 1 ∧
      0 < δ ∧ δ < 1 ∧ 3 ≤ N_L ∧ N_L ≤ N_U ∧
      (¬ ∃ E : Set ((Fin N_L → Bool × Bool × Bool) × (Fin N_U → Bool × Bool)),
        MeasurableSet E ∧
        1 - δ ≤ ((Measure.pi fun _ : Fin N_L ↦ P).prod
          (Measure.pi fun _ : Fin N_U ↦ inputMarginal P)).real E ∧
        ∀ p ∈ E, ∀ hθ ∈ ℋ,
          trueError P hθ ≤ generalizationBoundRHS (empiricalError p.1 hθ) C₁ 1 N_L N_U
            cΓ (disagreementRate P id id) (condIndepStrength P) C₂ δ) ∧
      ∀ hθ ∈ ℋ,
        let S₀ : Fin N_L → Bool × Bool × Bool := fun _ ↦ (true, true, true)
        δ < (Measure.pi fun _ : Fin N_L ↦ P).real {S₀} ∧
        empiricalError S₀ hθ = 0 ∧
        0 < trueError P hθ ∧
        generalizationBoundRHS (empiricalError S₀ hθ) C₁ 1 N_L N_U
          cΓ (disagreementRate P id id) (condIndepStrength P) C₂ δ < 0 := by
  obtain ⟨M, hM_gt⟩ :=
    exists_nat_gt (max 4 (max (250000 * C₁ ^ 2 / cΓ ^ 2) (250000 * C₂ ^ 2 / cΓ ^ 2)))
  have hM4_real : (4 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
  have hM4 : 4 < M := by exact_mod_cast hM4_real
  have hMC₁ : 250000 * C₁ ^ 2 / cΓ ^ 2 < (M : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hM_gt
  have hMC₂ : 250000 * C₂ ^ 2 / cΓ ^ 2 < (M : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hM_gt
  let N_L : ℕ := M ^ 2
  have hNL16 : 16 ≤ N_L := by
    have hM5 : 5 ≤ M := hM4
    calc 16 ≤ 5 * 5 := by decide
      _ ≤ M * M := Nat.mul_le_mul hM5 hM5
      _ = N_L := (sq M).symm
  have hNL3 : 3 ≤ N_L := by omega
  have hNL_pos : (0 : ℝ) < (N_L : ℝ) := by exact_mod_cast (by omega : 0 < N_L)
  let ε : ℝ := 1 / (8 * (N_L : ℝ))
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 100 := by
    have h100 : (100 : ℝ) ≤ 8 * (N_L : ℝ) := by
      have h16 : (16 : ℝ) ≤ (N_L : ℝ) := by exact_mod_cast hNL16
      linarith
    simpa [ε] using one_div_le_one_div_of_le (by norm_num) h100
  have h1mε_nn : 0 ≤ 1 - ε := by linarith
  have h_nn1 : 0 ≤ (1 - ε) ^ 2 := by positivity
  have h_nn2 : 0 ≤ ε * (1 - ε) := by positivity
  have h_nn3 : 0 ≤ (1 - ε) * ε := by positivity
  have h_nn4 : 0 ≤ ε ^ 2 := by positivity
  let P : Measure (Bool × Bool × Bool) :=
    ENNReal.ofReal ((1 - ε) ^ 2) • Measure.dirac (true, true, true) +
      ENNReal.ofReal (ε * (1 - ε)) • Measure.dirac (true, false, true) +
      ENNReal.ofReal ((1 - ε) * ε) • Measure.dirac (false, true, true) +
      ENNReal.ofReal (ε ^ 2) • Measure.dirac (false, false, true)
  let ℋ : Set (Bool × Bool → Bool) := {fun u ↦ u.1}
  let ℋ₁ : Set (Bool → Bool) := {id}
  let ℋ₂ : Set (Bool → Bool) := {id}
  have hP_univ : P Set.univ ≠ ⊤ := by
    simp [P]
  have hP_fin : ∀ S : Set (Bool × Bool × Bool), P S ≠ ⊤ := fun S ↦
    ne_top_of_le_ne_top hP_univ (measure_mono (Set.subset_univ S))
  have hprob : IsProbabilityMeasure P := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (hP_fin _) ENNReal.one_ne_top]
    simp only [P, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one,
      ENNReal.toReal_one]
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩, by simp⟩) (by simp),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩) (by simp),
      ENNReal.toReal_add (by simp) (by simp),
      ENNReal.toReal_ofReal h_nn1, ENNReal.toReal_ofReal h_nn2,
      ENNReal.toReal_ofReal h_nn3, ENNReal.toReal_ofReal h_nn4]
    ring⟩
  have hindep : AreViewsCondIndep P :=
    areViewsCondIndep_of_bool_singletons P hP_fin fun y ↦ by
      cases y
      · simp [P, Measure.real]
      · suffices (ENNReal.ofReal (ε ^ 2)).toReal * (ENNReal.ofReal ((1 - ε) ^ 2)).toReal =
            (ENNReal.ofReal ((1 - ε) * ε)).toReal * (ENNReal.ofReal (ε * (1 - ε))).toReal by
          simpa [P, Measure.real] using this
        rw [ENNReal.toReal_ofReal h_nn4, ENNReal.toReal_ofReal h_nn1,
          ENNReal.toReal_ofReal h_nn3, ENNReal.toReal_ofReal h_nn2]
        ring
  have herr1 : viewOneError P id = ε := by
    rw [viewOneError_eq_measureReal P Measurable.of_discrete, Measure.real]
    suffices (ENNReal.ofReal ((1 - ε) * ε) + ENNReal.ofReal (ε ^ 2)).toReal = ε by
      simpa [P] using this
    rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_ofReal h_nn3,
      ENNReal.toReal_ofReal h_nn4]
    ring
  have herr2 : viewTwoError P id = ε := by
    rw [viewTwoError_eq_measureReal P Measurable.of_discrete, Measure.real]
    suffices (ENNReal.ofReal (ε * (1 - ε)) + ENNReal.ofReal (ε ^ 2)).toReal = ε by
      simpa [P] using this
    rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_ofReal h_nn2,
      ENNReal.toReal_ofReal h_nn4]
    ring
  have hsuff : IsMultiViewSufficient P zeroOneLoss ℋ₁ ℋ₂ (1 / 100) := by
    refine ⟨⟨id, Set.mem_singleton id, Measurable.of_discrete, ?_⟩,
      ⟨id, Set.mem_singleton id, Measurable.of_discrete, ?_⟩⟩
    · rw [← viewOneError_def, herr1]
      exact hε_le
    · rw [← viewTwoError_def, herr2]
      exact hε_le
  have hvc : HasBoundedVCDim ℋ 1 := by
    rw [hasBoundedVCDim_iff]
    have hsub : jointSubsets ℋ =
        ({({u : Bool × Bool | u.1 = true})} : Set (Set (Bool × Bool))) := by
      ext S
      simp [ℋ]
    rw [hsub]
    exact hasVCDimLe_singleton _ 1
  have hdis : disagreementRate P id id = 2 * ε * (1 - ε) := by
    rw [disagreementRate_eq_measureReal P Measurable.of_discrete Measurable.of_discrete,
      Measure.real]
    suffices (ENNReal.ofReal (ε * (1 - ε)) + ENNReal.ofReal ((1 - ε) * ε)).toReal =
        2 * ε * (1 - ε) by
      simpa [P] using this
    rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_ofReal h_nn2,
      ENNReal.toReal_ofReal h_nn3]
    ring
  have hdis_le : disagreementRate P id id ≤ 1 / 50 := by
    rw [hdis]
    nlinarith [sq_nonneg ε]
  have hstr : condIndepStrength P = 1 :=
    (condIndepStrength_eq_one_iff P).mpr hindep
  let S₀ : Fin N_L → Bool × Bool × Bool := fun _ ↦ (true, true, true)
  have hS₀_prob : (1 / 2 : ℝ) < (Measure.pi fun _ : Fin N_L ↦ P).real {S₀} := by
    have hsing : ({S₀} : Set (Fin N_L → Bool × Bool × Bool)) =
        Set.univ.pi fun _ : Fin N_L ↦ ({(true, true, true)} : Set (Bool × Bool × Bool)) := by
      ext S
      simp [S₀, funext_iff]
    rw [Measure.real, hsing, Measure.pi_pi]
    have hpt : P {(true, true, true)} = ENNReal.ofReal ((1 - ε) ^ 2) := by
      simp [P]
    simp only [hpt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal h_nn1, ← pow_mul]
    have hbern : 1 + ((2 * N_L : ℕ) : ℝ) * (-ε) ≤ (1 + (-ε)) ^ (2 * N_L) :=
      one_add_mul_le_pow (by linarith) (2 * N_L)
    have hprod_eq : ((2 * N_L : ℕ) : ℝ) * ε = 1 / 4 := by
      push_cast
      simp only [ε]
      field_simp [hNL_pos.ne']
      norm_num
    have hmul_neg : ((2 * N_L : ℕ) : ℝ) * (-ε) = -(1 / 4) := by
      rw [mul_neg, hprod_eq]
    rw [show (1 - ε : ℝ) = 1 + (-ε) by ring]
    linarith
  have hemp0 : empiricalError S₀ (fun u : Bool × Bool ↦ u.1) = 0 := by
    simp [S₀, empiricalError_def, empiricalRisk_def, empiricalExpectation_def]
  have htrue : trueError P (fun u : Bool × Bool ↦ u.1) = ε := by
    rw [trueError_def]
    simpa [viewOneError_def, viewOneRisk_def, viewOneProj_def] using herr1
  have htrue_pos : 0 < trueError P (fun u : Bool × Bool ↦ u.1) := by
    rw [htrue]
    exact hε_pos
  have hrhs_neg :
      generalizationBoundRHS (empiricalError S₀ (fun u : Bool × Bool ↦ u.1)) C₁ 1 N_L N_L
        cΓ (disagreementRate P id id) (condIndepStrength P) C₂ (1 / 2) < 0 := by
    rw [generalizationBoundRHS_def, hemp0, unlabeledBenefit_def, unlabeledFraction_def, hstr]
    have hm_pos : (0 : ℝ) < (M : ℝ) := by linarith
    have hNL_cast : (N_L : ℝ) = (M : ℝ) ^ 2 := by
      push_cast [N_L]
      ring
    have hNL_ge1 : (1 : ℝ) ≤ (N_L : ℝ) := by exact_mod_cast (by omega : 1 ≤ N_L)
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hlog2_lt1 : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log zero_lt_two hexp1
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hlogNL_nn : 0 ≤ Real.log (N_L : ℝ) := Real.log_nonneg hNL_ge1
    have hlogM_le : Real.log (M : ℝ) ≤ (M : ℝ) - 1 := Real.log_le_sub_one_of_pos hm_pos
    have hlogNL_lt : Real.log (N_L : ℝ) < 2 * (M : ℝ) := by
      rw [hNL_cast, Real.log_pow]
      push_cast
      linarith
    have hnum1_nn : 0 ≤ Real.log (N_L : ℝ) + Real.log 2 := add_nonneg hlogNL_nn hlog2_nn
    have harg1_lt : (Real.log (N_L : ℝ) + Real.log 2) / (N_L : ℝ) < 3 / (M : ℝ) := by
      calc (Real.log (N_L : ℝ) + Real.log 2) / (N_L : ℝ)
          < (3 * (M : ℝ)) / (N_L : ℝ) :=
            div_lt_div_of_pos_right (by linarith) hNL_pos
        _ = 3 / (M : ℝ) := by
            rw [hNL_cast]
            field_simp [hm_pos.ne']
    have hpoly1 : 75 * C₁ ^ 2 < (M : ℝ) * cΓ ^ 2 := by
      have h1 : 250000 * C₁ ^ 2 < (M : ℝ) * cΓ ^ 2 :=
        (div_lt_iff₀ (sq_pos_of_pos hcΓ)).mp hMC₁
      have h2 : 75 * C₁ ^ 2 ≤ 250000 * C₁ ^ 2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg C₁)
      exact h2.trans_lt h1
    have hterm1_lt :
        C₁ * √((Real.log (N_L : ℝ) + Real.log 2) / (N_L : ℝ)) < cΓ / 5 := by
      have h1 :
          C₁ ^ 2 * ((Real.log (N_L : ℝ) + Real.log 2) / (N_L : ℝ)) < (cΓ / 5) ^ 2 := by
        calc C₁ ^ 2 * ((Real.log (N_L : ℝ) + Real.log 2) / (N_L : ℝ))
            < C₁ ^ 2 * (3 / (M : ℝ)) :=
              mul_lt_mul_of_pos_left harg1_lt (sq_pos_of_pos hC₁)
          _ = (3 * C₁ ^ 2) / (M : ℝ) := by ring
          _ < cΓ ^ 2 / 25 := by
              rw [div_lt_div_iff₀ hm_pos (by norm_num)]
              linarith
          _ = (cΓ / 5) ^ 2 := by ring
      rw [← Real.sqrt_sq hC₁.le, ← Real.sqrt_mul (sq_pos_of_pos hC₁).le,
        ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ cΓ / 5)]
      exact Real.sqrt_lt_sqrt (mul_nonneg (sq_nonneg C₁) (div_nonneg hnum1_nn hNL_pos.le)) h1
    have harg2_lt : Real.log 2 / ((N_L : ℝ) + (N_L : ℝ)) < 3 / (M : ℝ) := by
      have hM_le_sq : (M : ℝ) ≤ (M : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by decide)
      have hlog_mul : Real.log 2 * (M : ℝ) < 1 * (M : ℝ) :=
        mul_lt_mul_of_pos_right hlog2_lt1 hm_pos
      have h1 : Real.log 2 / ((N_L : ℝ) + (N_L : ℝ)) < 1 / (M : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hm_pos, hNL_cast]
        linarith
      linarith [show (1 : ℝ) / (M : ℝ) < 3 / (M : ℝ) from
        div_lt_div_of_pos_right (by norm_num) hm_pos]
    have hpoly2 : 75 * C₂ ^ 2 < (M : ℝ) * cΓ ^ 2 := by
      have h1 : 250000 * C₂ ^ 2 < (M : ℝ) * cΓ ^ 2 :=
        (div_lt_iff₀ (sq_pos_of_pos hcΓ)).mp hMC₂
      have h2 : 75 * C₂ ^ 2 ≤ 250000 * C₂ ^ 2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg C₂)
      exact h2.trans_lt h1
    have hterm2_lt :
        C₂ * √(Real.log 2 / ((N_L : ℝ) + (N_L : ℝ))) < cΓ / 5 := by
      have h1 : C₂ ^ 2 * (Real.log 2 / ((N_L : ℝ) + (N_L : ℝ))) < (cΓ / 5) ^ 2 := by
        calc C₂ ^ 2 * (Real.log 2 / ((N_L : ℝ) + (N_L : ℝ)))
            < C₂ ^ 2 * (3 / (M : ℝ)) :=
              mul_lt_mul_of_pos_left harg2_lt (sq_pos_of_pos hC₂)
          _ = (3 * C₂ ^ 2) / (M : ℝ) := by ring
          _ < cΓ ^ 2 / 25 := by
              rw [div_lt_div_iff₀ hm_pos (by norm_num)]
              linarith
          _ = (cΓ / 5) ^ 2 := by ring
      rw [← Real.sqrt_sq hC₂.le, ← Real.sqrt_mul (sq_pos_of_pos hC₂).le,
        ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ cΓ / 5)]
      exact Real.sqrt_lt_sqrt (mul_nonneg (sq_nonneg C₂) (div_nonneg hlog2_nn (by positivity))) h1
    have hfrac_eq : (N_L : ℝ) / ((N_L : ℝ) + (N_L : ℝ)) = 1 / 2 := by
      field_simp [hNL_pos.ne']
      ring
    have hinv2 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    have hben_ge :
        2 / 5 * cΓ ≤ cΓ * (1 / 2) * (1 - disagreementRate P id id) * 1 := by
      nlinarith
    rw [Nat.cast_one, div_one, one_mul, hinv2, hfrac_eq]
    linarith
  have hno_pac :
      ¬ ∃ E : Set ((Fin N_L → Bool × Bool × Bool) × (Fin N_L → Bool × Bool)),
        MeasurableSet E ∧
        1 - (1 / 2 : ℝ) ≤ ((Measure.pi fun _ : Fin N_L ↦ P).prod
          (Measure.pi fun _ : Fin N_L ↦ inputMarginal P)).real E ∧
        ∀ p ∈ E, ∀ hθ ∈ ℋ,
          trueError P hθ ≤ generalizationBoundRHS (empiricalError p.1 hθ) C₁ 1 N_L N_L
            cΓ (disagreementRate P id id) (condIndepStrength P) C₂ (1 / 2) := by
    rintro ⟨E, _, hE_prob, hE_bound⟩
    let μL : Measure (Fin N_L → Bool × Bool × Bool) := Measure.pi fun _ : Fin N_L ↦ P
    let μU : Measure (Fin N_L → Bool × Bool) := Measure.pi fun _ : Fin N_L ↦ inputMarginal P
    let μ := μL.prod μU
    let A : Set ((Fin N_L → Bool × Bool × Bool) × (Fin N_L → Bool × Bool)) :=
      ({S₀} : Set (Fin N_L → Bool × Bool × Bool)) ×ˢ Set.univ
    have hS₀_meas : MeasurableSet ({S₀} : Set (Fin N_L → Bool × Bool × Bool)) := by
      have hsing : ({S₀} : Set (Fin N_L → Bool × Bool × Bool)) =
          Set.univ.pi fun _ : Fin N_L ↦
            ({(true, true, true)} : Set (Bool × Bool × Bool)) := by
        ext S
        simp [S₀, funext_iff]
      rw [hsing]
      exact MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ MeasurableSet.of_discrete
    have hA_meas : MeasurableSet A := hS₀_meas.prod MeasurableSet.univ
    have hA_prob : (1 / 2 : ℝ) < μ.real A := by
      have hprod : μ A = μL {S₀} * μU Set.univ := Measure.prod_prod {S₀} Set.univ
      have hμU_univ : μU Set.univ = 1 := measure_univ
      rw [Measure.real, hprod, hμU_univ, mul_one, ← Measure.real]
      exact hS₀_prob
    have hEA_nonempty : (E ∩ A).Nonempty := by
      by_contra hemp
      have hdisj : Disjoint E A := Set.disjoint_iff_inter_eq_empty.mpr
        (Set.not_nonempty_iff_eq_empty.mp hemp)
      have hunion_le : μ.real (E ∪ A) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      rw [measureReal_union hdisj hA_meas] at hunion_le
      linarith
    obtain ⟨p, hpE, hpA⟩ := hEA_nonempty
    have hp1 : p.1 = S₀ := by simpa [A] using hpA
    have hle := hE_bound p hpE (fun u : Bool × Bool ↦ u.1) (Set.mem_singleton _)
    rw [hp1] at hle
    linarith
  refine ⟨P, ℋ, ℋ₁, ℋ₂, N_L, N_L, 1 / 2, hprob, hindep, hsuff, hvc,
    by norm_num, by norm_num, hNL3, le_rfl, hno_pac, ?_⟩
  dsimp only
  rintro hθ rfl
  exact ⟨hS₀_prob, hemp0, htrue_pos, hrhs_neg⟩

end Theorem37Errata

end Papers.arxiv_2510_07509
