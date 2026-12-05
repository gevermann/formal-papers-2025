module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Chugg, Tyron Lardy, Aaditya Ramdas,
   Peter Grünwald, "On admissibility in post-hoc hypothesis testing", arXiv:2508.00770,
   https://arxiv.org/abs/2508.00770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import PaperLib.Probability.Decision.NeymanPearson
public import PaperLib.Statistics.Sequential.EProcess

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm

/-!
# Core Definitions for Post-Hoc Hypothesis Testing

This module defines the core decision-theoretic objects of Chugg, Lardy, Ramdas, and Grünwald,
*On admissibility in post-hoc hypothesis testing* (`arXiv:2508.00770`): loss families, randomized
and binary test families, associated post-hoc e-variables, type-I and type-II risk,
$\Gamma$-admissibility, and Grünwald's G-admissibility.

## Main declarations

- `Papers.arxiv_2508_00770.LossFamily`: family of positive type-I and type-II losses indexed by
  a preordered scenario type `ℬ` with nondecreasing type-I loss.
- `Papers.arxiv_2508_00770.IsTestFamily`, `Papers.arxiv_2508_00770.IsBinaryTestFamily`:
  randomized and binary post-hoc test families built on `ProbabilityTheory.IsRandomizedTest`.
- `Papers.arxiv_2508_00770.eValueENNReal`, `Papers.arxiv_2508_00770.eValueOfTest`: the
  associated post-hoc e-variable $E_\delta(x) = \sup_{b \in \mathcal{B}} L_b(0, \delta(x, b))$.
- `Papers.arxiv_2508_00770.typeIRisk`, `Papers.arxiv_2508_00770.compositeTypeIRisk`,
  `Papers.arxiv_2508_00770.IsTypeIRiskSafe`, `Papers.arxiv_2508_00770.IsSimpleTypeIRiskSafe`:
  type-I risk and type-I risk safety (in `ℝ≥0∞` to avoid `Real.sSup` unboundedness defaults).
- `Papers.arxiv_2508_00770.constAdversaries`, `Papers.arxiv_2508_00770.allAdversaries`,
  `Papers.arxiv_2508_00770.typeIIRisk`, `Papers.arxiv_2508_00770.IsWeaklyPreferable`,
  `Papers.arxiv_2508_00770.IsStrictlyPreferable`, `Papers.arxiv_2508_00770.IsGammaAdmissible`,
  `Papers.arxiv_2508_00770.IsBinaryGammaAdmissible`, `Papers.arxiv_2508_00770.IsGAdmissible`:
  adversary classes, type-II risk, $\Gamma$-admissibility, and G-admissibility.

## Source correspondence

Source files: `body.tex`,
`appendix.tex` (`arXiv:2508.00770`).

- Section 2: `LossFamily`, `expectedTypeILoss`,
  `expectedTypeIILoss`, `IsTestFamily`, `IsBinaryTestFamily`, `eValueENNReal`, `eValueOfTest`,
  `typeIRisk`, `compositeTypeIRisk`, `IsTypeIRiskSafe`.
- Section 2.1: `allAdversaries`, `constAdversaries`, `typeIIRisk`, `IsWeaklyPreferable`,
  `IsStrictlyPreferable`,
  `IsGammaAdmissible`, `IsBinaryGammaAdmissible`.
- Section 2.2: `lossSpan`, `HasLossGtOne`.
- Appendix B: `IsGAdmissible`.

## Formalization Notes

See `README.md#formalization-notes` for compiled-source discrepancies and repaired statements.
-/

public section

namespace Papers.arxiv_2508_00770

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### Loss families -/

/-- A family of post-hoc hypothesis testing loss functions $\{L_b\}_{b \in \mathcal{B}}$ with
$L_b(0,0) = L_b(1,1) = 0$, positive false-positive loss `typeI b` $= L_b(0,1) > 0$, positive
false-negative loss `typeII b` $= L_b(1,0) > 0$, and nondecreasing type-I loss in $b$. -/
@[ext]
structure LossFamily (ℬ : Type*) [Preorder ℬ] where
  /-- Type-I (false positive) loss $L_b(0, 1) > 0$. -/
  typeI : ℬ → ℝ
  /-- Type-II (false negative) loss $L_b(1, 0) > 0$. -/
  typeII : ℬ → ℝ
  /-- Positivity of type-I losses. -/
  typeI_pos : ∀ b, 0 < typeI b
  /-- Positivity of type-II losses. -/
  typeII_pos : ∀ b, 0 < typeII b
  /-- Nondecreasing monotonicity of type-I losses in the scenario index $b$. -/
  typeI_mono : Monotone typeI

section LossAPI

variable {ℬ : Type*} [Preorder ℬ]

/-- Type-I losses are nonnegative. -/
lemma LossFamily.typeI_nonneg (L : LossFamily ℬ) (b : ℬ) : 0 ≤ L.typeI b :=
  (L.typeI_pos b).le

/-- Type-I losses are nonzero. -/
lemma LossFamily.typeI_ne_zero (L : LossFamily ℬ) (b : ℬ) : L.typeI b ≠ 0 :=
  (L.typeI_pos b).ne'

/-- Type-II losses are nonnegative. -/
lemma LossFamily.typeII_nonneg (L : LossFamily ℬ) (b : ℬ) : 0 ≤ L.typeII b :=
  (L.typeII_pos b).le

/-- Type-II losses are nonzero. -/
lemma LossFamily.typeII_ne_zero (L : LossFamily ℬ) (b : ℬ) : L.typeII b ≠ 0 :=
  (L.typeII_pos b).ne'

/-- The span $\mathcal{L} = \{L_b(0, 1) : b \in \mathcal{B}\}$ of type-I losses. -/
def lossSpan (L : LossFamily ℬ) : Set ℝ :=
  Set.range L.typeI

/-- Definitional expansion of `lossSpan`. -/
lemma lossSpan_def (L : LossFamily ℬ) : lossSpan L = Set.range L.typeI :=
  (rfl)

/-- Membership characterization for `lossSpan`. -/
@[simp]
lemma mem_lossSpan_iff {L : LossFamily ℬ} {y : ℝ} : y ∈ lossSpan L ↔ ∃ b, L.typeI b = y :=
  (Iff.rfl)

/-- The supremum $\sup_{b \in \mathcal{B}} L_b(0, 1)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def supTypeILoss (L : LossFamily ℬ) : ℝ≥0∞ :=
  ⨆ b : ℬ, ENNReal.ofReal (L.typeI b)

/-- Definitional expansion of `supTypeILoss`. -/
lemma supTypeILoss_def (L : LossFamily ℬ) :
    supTypeILoss L = ⨆ b : ℬ, ENNReal.ofReal (L.typeI b) :=
  (rfl)

/-- Each type-I loss is bounded above by `supTypeILoss L`. -/
lemma le_supTypeILoss (L : LossFamily ℬ) (b : ℬ) :
    ENNReal.ofReal (L.typeI b) ≤ supTypeILoss L :=
  le_iSup (fun b' ↦ ENNReal.ofReal (L.typeI b')) b

/-- The infimum $\inf_{b \in \mathcal{B}} L_b(0, 1)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def infTypeILoss (L : LossFamily ℬ) : ℝ≥0∞ :=
  ⨅ b : ℬ, ENNReal.ofReal (L.typeI b)

/-- Definitional expansion of `infTypeILoss`. -/
lemma infTypeILoss_def (L : LossFamily ℬ) :
    infTypeILoss L = ⨅ b : ℬ, ENNReal.ofReal (L.typeI b) :=
  (rfl)

/-- Every type-I loss is bounded below by `infTypeILoss L`. -/
lemma infTypeILoss_le (L : LossFamily ℬ) (b : ℬ) :
    infTypeILoss L ≤ ENNReal.ofReal (L.typeI b) :=
  iInf_le (fun b' ↦ ENNReal.ofReal (L.typeI b')) b

/-- Non-triviality standing assumption: there exists a scenario with $L_b(0, 1) > 1$. -/
def HasLossGtOne (L : LossFamily ℬ) : Prop :=
  ∃ b : ℬ, 1 < L.typeI b

/-- Definitional expansion of `HasLossGtOne`. -/
lemma hasLossGtOne_def (L : LossFamily ℬ) : HasLossGtOne L = ∃ b : ℬ, 1 < L.typeI b :=
  (rfl)

/-- Equivalence characterization of `HasLossGtOne`. -/
@[simp]
lemma hasLossGtOne_iff {L : LossFamily ℬ} : HasLossGtOne L ↔ ∃ b : ℬ, 1 < L.typeI b :=
  (Iff.rfl)

/-- Expected type-I loss $L_b(0, p) = L_b(0, 1) p$ for rejection probability $p$. -/
def expectedTypeILoss (L : LossFamily ℬ) (b : ℬ) (p : ℝ) : ℝ :=
  L.typeI b * p

/-- Definitional expansion of `expectedTypeILoss`. -/
lemma expectedTypeILoss_def (L : LossFamily ℬ) (b : ℬ) (p : ℝ) :
    expectedTypeILoss L b p = L.typeI b * p :=
  (rfl)

/-- Application simplification for `expectedTypeILoss`. -/
@[simp]
lemma expectedTypeILoss_apply (L : LossFamily ℬ) (b : ℬ) (p : ℝ) :
    expectedTypeILoss L b p = L.typeI b * p :=
  (rfl)

/-- Expected type-II loss $L_b(1, p) = L_b(1, 0) (1 - p)$ for rejection probability $p$. -/
def expectedTypeIILoss (L : LossFamily ℬ) (b : ℬ) (p : ℝ) : ℝ :=
  L.typeII b * (1 - p)

/-- Definitional expansion of `expectedTypeIILoss`. -/
lemma expectedTypeIILoss_def (L : LossFamily ℬ) (b : ℬ) (p : ℝ) :
    expectedTypeIILoss L b p = L.typeII b * (1 - p) :=
  (rfl)

/-- Application simplification for `expectedTypeIILoss`. -/
@[simp]
lemma expectedTypeIILoss_apply (L : LossFamily ℬ) (b : ℬ) (p : ℝ) :
    expectedTypeIILoss L b p = L.typeII b * (1 - p) :=
  (rfl)

/-- Canonical single-loss family on `Unit` with type-I loss `l₀ > 0` and type-II loss `l₁ > 0`. -/
def LossFamily.single {l₀ l₁ : ℝ} (hl₀ : 0 < l₀) (hl₁ : 0 < l₁) : LossFamily Unit where
  typeI := fun _ ↦ l₀
  typeII := fun _ ↦ l₁
  typeI_pos := fun _ ↦ hl₀
  typeII_pos := fun _ ↦ hl₁
  typeI_mono := fun _ _ _ ↦ le_rfl

/-- Standard post-hoc loss family on $[1, \infty)$ with $L_b(0, 1) = b$ and $L_b(1, 0) = 1$. -/
def LossFamily.stdLinear : LossFamily (Set.Ici (1 : ℝ)) where
  typeI := fun b ↦ (b : ℝ)
  typeII := fun _ ↦ 1
  typeI_pos := fun b ↦ lt_of_lt_of_le zero_lt_one b.2
  typeII_pos := fun _ ↦ zero_lt_one
  typeI_mono := fun _ _ h ↦ h

end LossAPI

/-! ### Randomized and binary test families -/

section TestFamilies

variable {𝒳 ℬ : Type*} [MeasurableSpace 𝒳]

/-- A (possibly randomized) test family $\delta : \mathcal{X} \times \mathcal{B} \to [0, 1]$: for
each fixed scenario $b \in \mathcal{B}$, the map $x \mapsto \delta(x, b)$ is a measurable
randomized hypothesis test in the sense of `ProbabilityTheory.IsRandomizedTest`. -/
def IsTestFamily (δ : 𝒳 → ℬ → ℝ) : Prop :=
  ∀ b : ℬ, IsRandomizedTest (fun x ↦ δ x b)

/-- Definitional expansion of `IsTestFamily`. -/
lemma isTestFamily_def (δ : 𝒳 → ℬ → ℝ) :
    IsTestFamily δ = ∀ b : ℬ, IsRandomizedTest (fun x ↦ δ x b) :=
  (rfl)

/-- Equivalence characterization of `IsTestFamily`. -/
@[simp]
lemma isTestFamily_iff {δ : 𝒳 → ℬ → ℝ} :
    IsTestFamily δ ↔ ∀ b : ℬ, IsRandomizedTest (fun x ↦ δ x b) :=
  (Iff.rfl)

/-- Measurability of $x \mapsto \delta(x, b)$ for any test family $\delta$. -/
lemma IsTestFamily.measurable_eval {δ : 𝒳 → ℬ → ℝ} (hδ : IsTestFamily δ) (b : ℬ) :
    Measurable (fun x ↦ δ x b) :=
  (hδ b).measurable

/-- Values of a test family lie in $[0, 1]$. -/
lemma IsTestFamily.mem_Icc {δ : 𝒳 → ℬ → ℝ} (hδ : IsTestFamily δ) (x : 𝒳) (b : ℬ) :
    δ x b ∈ Icc (0 : ℝ) 1 :=
  (hδ b).mem_Icc x

/-- Values of a test family are nonnegative. -/
lemma IsTestFamily.nonneg {δ : 𝒳 → ℬ → ℝ} (hδ : IsTestFamily δ) (x : 𝒳) (b : ℬ) :
    0 ≤ δ x b :=
  (hδ b).nonneg x

/-- Values of a test family are at most $1$. -/
lemma IsTestFamily.le_one {δ : 𝒳 → ℬ → ℝ} (hδ : IsTestFamily δ) (x : 𝒳) (b : ℬ) :
    δ x b ≤ 1 :=
  (hδ b).le_one x

/-- A binary test family $\varphi : \mathcal{X} \times \mathcal{B} \to \{0, 1\}$. -/
def IsBinaryTestFamily (φ : 𝒳 → ℬ → ℝ) : Prop :=
  IsTestFamily φ ∧ ∀ x b, φ x b = 0 ∨ φ x b = 1

/-- Definitional expansion of `IsBinaryTestFamily`. -/
lemma isBinaryTestFamily_def (φ : 𝒳 → ℬ → ℝ) :
    IsBinaryTestFamily φ = (IsTestFamily φ ∧ ∀ x b, φ x b = 0 ∨ φ x b = 1) :=
  (rfl)

/-- Equivalence characterization of `IsBinaryTestFamily`. -/
@[simp]
lemma isBinaryTestFamily_iff {φ : 𝒳 → ℬ → ℝ} :
    IsBinaryTestFamily φ ↔ IsTestFamily φ ∧ ∀ x b, φ x b = 0 ∨ φ x b = 1 :=
  (Iff.rfl)

/-- Every binary test family is in particular a test family. -/
lemma IsBinaryTestFamily.isTestFamily {φ : 𝒳 → ℬ → ℝ} (hφ : IsBinaryTestFamily φ) :
    IsTestFamily φ :=
  hφ.1

/-- Every value of a binary test family is either $0$ or $1$. -/
lemma IsBinaryTestFamily.zero_or_one {φ : 𝒳 → ℬ → ℝ} (hφ : IsBinaryTestFamily φ) (x : 𝒳) (b : ℬ) :
    φ x b = 0 ∨ φ x b = 1 :=
  hφ.2 x b

end TestFamilies

/-! ### Associated e-variables and type-I risk -/

section EValueAndRisk

variable {𝒳 ℬ : Type*} [Preorder ℬ]

/-- Extended nonnegative associated e-variable
$E_\delta(x) = \sup_{b \in \mathcal{B}} L_b(0, 1)\,\delta(x, b)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def eValueENNReal (L : LossFamily ℬ) (δ : 𝒳 → ℬ → ℝ) (x : 𝒳) : ℝ≥0∞ :=
  ⨆ b : ℬ, ENNReal.ofReal (L.typeI b * δ x b)

/-- Definitional expansion of `eValueENNReal`. -/
lemma eValueENNReal_def (L : LossFamily ℬ) (δ : 𝒳 → ℬ → ℝ) (x : 𝒳) :
    eValueENNReal L δ x = ⨆ b : ℬ, ENNReal.ofReal (L.typeI b * δ x b) :=
  (rfl)

/-- Pointwise lower bound by any scenario $b \in \mathcal{B}$. -/
lemma ofReal_mul_le_eValueENNReal (L : LossFamily ℬ) (δ : 𝒳 → ℬ → ℝ) (x : 𝒳) (b : ℬ) :
    ENNReal.ofReal (L.typeI b * δ x b) ≤ eValueENNReal L δ x :=
  le_iSup (fun b' ↦ ENNReal.ofReal (L.typeI b' * δ x b')) b

/-- Pointwise upper bound on `eValueENNReal` by `supTypeILoss L` for any test family. -/
lemma eValueENNReal_le_supTypeILoss [MeasurableSpace 𝒳] {L : LossFamily ℬ} {δ : 𝒳 → ℬ → ℝ}
    (hδ : IsTestFamily δ) (x : 𝒳) :
    eValueENNReal L δ x ≤ supTypeILoss L := by
  refine iSup_le fun b ↦ ?_
  calc ENNReal.ofReal (L.typeI b * δ x b)
      ≤ ENNReal.ofReal (L.typeI b) :=
        ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (L.typeI_nonneg b) (hδ.le_one x b))
    _ ≤ supTypeILoss L := le_supTypeILoss L b

/-- Monotonicity of `eValueENNReal` in the test family. -/
lemma eValueENNReal_mono {L : LossFamily ℬ} {δ φ : 𝒳 → ℬ → ℝ}
    (h : ∀ x b, δ x b ≤ φ x b) (x : 𝒳) :
    eValueENNReal L δ x ≤ eValueENNReal L φ x :=
  iSup_mono fun b ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h x b) (L.typeI_nonneg b))

/-- Real-valued associated e-variable
$E_\delta(x) = (\sup_{b} L_b(0, 1)\,\delta(x, b)).\mathrm{toReal}$. -/
noncomputable def eValueOfTest (L : LossFamily ℬ) (δ : 𝒳 → ℬ → ℝ) (x : 𝒳) : ℝ :=
  (eValueENNReal L δ x).toReal

/-- Definitional expansion of `eValueOfTest`. -/
lemma eValueOfTest_def (L : LossFamily ℬ) (δ : 𝒳 → ℬ → ℝ) (x : 𝒳) :
    eValueOfTest L δ x = (eValueENNReal L δ x).toReal :=
  (rfl)

/-- `eValueOfTest` is always nonnegative. -/
lemma eValueOfTest_nonneg (L : LossFamily ℬ) (δ : 𝒳 → ℬ → ℝ) (x : 𝒳) :
    0 ≤ eValueOfTest L δ x :=
  ENNReal.toReal_nonneg

/-- Pointwise lower bound `L.typeI b * δ x b ≤ eValueOfTest L δ x` when `eValueENNReal` is
finite. -/
lemma mul_le_eValueOfTest {L : LossFamily ℬ} {δ : 𝒳 → ℬ → ℝ} {x : 𝒳}
    (hfin : eValueENNReal L δ x ≠ ∞) (b : ℬ) :
    L.typeI b * δ x b ≤ eValueOfTest L δ x := by
  by_cases h0 : 0 ≤ L.typeI b * δ x b
  · rw [eValueOfTest_def, ← ENNReal.toReal_ofReal h0]
    exact ENNReal.toReal_mono hfin (ofReal_mul_le_eValueENNReal L δ x b)
  · exact le_trans (le_of_not_ge h0) (eValueOfTest_nonneg L δ x)

end EValueAndRisk

section TypeIRisk

variable {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] [Preorder ℬ]

/-- Pointwise type-I risk $\mathcal{R}_P(\delta) = \mathbb{E}_P[E_\delta(X)]$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def typeIRisk (P : Measure 𝒳) (L : LossFamily ℬ) (δ : 𝒳 → ℬ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, eValueENNReal L δ x ∂P

/-- Definitional expansion of `typeIRisk`. -/
lemma typeIRisk_def (P : Measure 𝒳) (L : LossFamily ℬ) (δ : 𝒳 → ℬ → ℝ) :
    typeIRisk P L δ = ∫⁻ x, eValueENNReal L δ x ∂P :=
  (rfl)

/-- Composite type-I risk $\mathcal{R}_{\mathcal{P}}(\delta) = \sup_{P \in \mathcal{P}}
\mathcal{R}_P(\delta)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def compositeTypeIRisk (Pset : Set (Measure 𝒳)) (L : LossFamily ℬ)
    (δ : 𝒳 → ℬ → ℝ) : ℝ≥0∞ :=
  ⨆ P ∈ Pset, typeIRisk P L δ

/-- Definitional expansion of `compositeTypeIRisk`. -/
lemma compositeTypeIRisk_def (Pset : Set (Measure 𝒳)) (L : LossFamily ℬ) (δ : 𝒳 → ℬ → ℝ) :
    compositeTypeIRisk Pset L δ = ⨆ P ∈ Pset, typeIRisk P L δ :=
  (rfl)

/-- For a singleton null $\mathcal{P} = \{P\}$, `compositeTypeIRisk` reduces to `typeIRisk`. -/
@[simp]
lemma compositeTypeIRisk_singleton (P : Measure 𝒳) (L : LossFamily ℬ) (δ : 𝒳 → ℬ → ℝ) :
    compositeTypeIRisk {P} L δ = typeIRisk P L δ := by
  simp [compositeTypeIRisk_def]

/-- Type-I risk safety for a composite null $\mathcal{P}$: $\delta$ is a test family whose
associated e-variable is $P$-a.e. measurable and satisfies $\mathcal{R}_P(\delta) \le 1$ for every
$P \in \mathcal{P}$. -/
def IsTypeIRiskSafe (Pset : Set (Measure 𝒳)) (L : LossFamily ℬ) (δ : 𝒳 → ℬ → ℝ) : Prop :=
  IsTestFamily δ ∧ ∀ P ∈ Pset, AEMeasurable (eValueENNReal L δ) P ∧ typeIRisk P L δ ≤ 1

/-- Definitional expansion of `IsTypeIRiskSafe`. -/
lemma isTypeIRiskSafe_def (Pset : Set (Measure 𝒳)) (L : LossFamily ℬ) (δ : 𝒳 → ℬ → ℝ) :
    IsTypeIRiskSafe Pset L δ =
      (IsTestFamily δ ∧ ∀ P ∈ Pset, AEMeasurable (eValueENNReal L δ) P ∧ typeIRisk P L δ ≤ 1) :=
  (rfl)

/-- Equivalence characterization of `IsTypeIRiskSafe`. -/
@[simp]
lemma isTypeIRiskSafe_iff {Pset : Set (Measure 𝒳)} {L : LossFamily ℬ} {δ : 𝒳 → ℬ → ℝ} :
    IsTypeIRiskSafe Pset L δ ↔
      IsTestFamily δ ∧ ∀ P ∈ Pset, AEMeasurable (eValueENNReal L δ) P ∧ typeIRisk P L δ ≤ 1 :=
  (Iff.rfl)

/-- Type-I risk safety for a simple null $P$. -/
def IsSimpleTypeIRiskSafe (P : Measure 𝒳) (L : LossFamily ℬ) (δ : 𝒳 → ℬ → ℝ) : Prop :=
  IsTypeIRiskSafe {P} L δ

/-- Definitional expansion of `IsSimpleTypeIRiskSafe`. -/
lemma isSimpleTypeIRiskSafe_def (P : Measure 𝒳) (L : LossFamily ℬ) (δ : 𝒳 → ℬ → ℝ) :
    IsSimpleTypeIRiskSafe P L δ = IsTypeIRiskSafe {P} L δ :=
  (rfl)

/-- Characterization of simple type-I risk safety. -/
@[simp]
lemma isSimpleTypeIRiskSafe_iff {P : Measure 𝒳} {L : LossFamily ℬ} {δ : 𝒳 → ℬ → ℝ} :
    IsSimpleTypeIRiskSafe P L δ ↔
      IsTestFamily δ ∧ AEMeasurable (eValueENNReal L δ) P ∧ typeIRisk P L δ ≤ 1 := by
  simp [IsSimpleTypeIRiskSafe, IsTypeIRiskSafe]

/-- Type-I risk safety implies `compositeTypeIRisk Pset L δ ≤ 1`. -/
lemma IsTypeIRiskSafe.compositeTypeIRisk_le_one {Pset : Set (Measure 𝒳)} {L : LossFamily ℬ}
    {δ : 𝒳 → ℬ → ℝ} (h : IsTypeIRiskSafe Pset L δ) :
    compositeTypeIRisk Pset L δ ≤ 1 :=
  iSup₂_le fun P hP ↦ (h.2 P hP).2

/-- A simple type-I risk safe test family has $P$-a.e. finite `eValueENNReal`. -/
lemma IsSimpleTypeIRiskSafe.ae_eValueENNReal_ne_top {P : Measure 𝒳} {L : LossFamily ℬ}
    {δ : 𝒳 → ℬ → ℝ} (h : IsSimpleTypeIRiskSafe P L δ) :
    ∀ᵐ x ∂P, eValueENNReal L δ x ≠ ∞ := by
  have hlt : ∫⁻ x, eValueENNReal L δ x ∂P < ∞ :=
    lt_of_le_of_lt ((isSimpleTypeIRiskSafe_iff.mp h).2.2) ENNReal.one_lt_top
  exact ae_lt_top' (isSimpleTypeIRiskSafe_iff.mp h).2.1 hlt.ne |>.mono fun _ hx ↦ hx.ne

/-- For any simple type-I risk safe test family, `eValueOfTest L δ` has integral equal to
`(typeIRisk P L δ).toReal`. -/
lemma IsSimpleTypeIRiskSafe.integral_eValueOfTest {P : Measure 𝒳} {L : LossFamily ℬ}
    {δ : 𝒳 → ℬ → ℝ} (h : IsSimpleTypeIRiskSafe P L δ) :
    ∫ x, eValueOfTest L δ x ∂P = (typeIRisk P L δ).toReal := by
  simp_rw [eValueOfTest_def, typeIRisk_def]
  exact integral_toReal (isSimpleTypeIRiskSafe_iff.mp h).2.1
    (h.ae_eValueENNReal_ne_top.mono fun _ hx ↦ hx.lt_top)

/-- For any simple type-I risk safe test family, `eValueOfTest L δ` is an e-variable under $P$. -/
lemma IsSimpleTypeIRiskSafe.isEVariable {P : Measure 𝒳} {L : LossFamily ℬ}
    {δ : 𝒳 → ℬ → ℝ} (h : IsSimpleTypeIRiskSafe P L δ) :
    IsEVariable (eValueOfTest L δ) P := by
  have hmeas : AEMeasurable (eValueENNReal L δ) P := (isSimpleTypeIRiskSafe_iff.mp h).2.1
  have hrisk : typeIRisk P L δ ≤ 1 := (isSimpleTypeIRiskSafe_iff.mp h).2.2
  have hfin : ∫⁻ x, eValueENNReal L δ x ∂P < ∞ := lt_of_le_of_lt hrisk ENNReal.one_lt_top
  have hint : Integrable (eValueOfTest L δ) P := by
    refine ⟨hmeas.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ eValueOfTest_nonneg L δ x)]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hfin
    exact ENNReal.ofReal_toReal_le
  rw [isEVariable_iff]
  refine ⟨hint, Eventually.of_forall (eValueOfTest_nonneg L δ), ?_⟩
  rw [h.integral_eValueOfTest]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hrisk)

/-- For any simple type-I risk safe test family,
`typeIRisk P L δ = ENNReal.ofReal (∫ x, E_δ x ∂P)`. -/
lemma IsSimpleTypeIRiskSafe.typeIRisk_eq_ofReal_integral {P : Measure 𝒳} {L : LossFamily ℬ}
    {δ : 𝒳 → ℬ → ℝ} (h : IsSimpleTypeIRiskSafe P L δ) :
    typeIRisk P L δ = ENNReal.ofReal (∫ x, eValueOfTest L δ x ∂P) := by
  rw [h.integral_eValueOfTest, ENNReal.ofReal_toReal]
  exact (lt_of_le_of_lt ((isSimpleTypeIRiskSafe_iff.mp h).2.2) ENNReal.one_lt_top).ne

/-- Simple type-I risk safety implies $\mathbb{E}_P[\delta(X, b)] \le L_b(0, 1)^{-1}$ for all
$b$. -/
lemma IsSimpleTypeIRiskSafe.testPower_le_inv_typeI {P : Measure 𝒳} [IsFiniteMeasure P]
    {L : LossFamily ℬ} {δ : 𝒳 → ℬ → ℝ} (h : IsSimpleTypeIRiskSafe P L δ) (b : ℬ) :
    testPower (fun x ↦ δ x b) P ≤ (L.typeI b)⁻¹ := by
  have hδ := (isSimpleTypeIRiskSafe_iff.mp h).1
  have hE := h.isEVariable
  have hint : Integrable (fun x ↦ L.typeI b * δ x b) P :=
    ((hδ b).integrable P).const_mul (L.typeI b)
  have hle : (fun x ↦ L.typeI b * δ x b) ≤ᵐ[P] eValueOfTest L δ :=
    h.ae_eValueENNReal_ne_top.mono fun x hx ↦ mul_le_eValueOfTest hx b
  have hint_le : L.typeI b * testPower (fun x ↦ δ x b) P ≤ 1 := by
    calc L.typeI b * testPower (fun x ↦ δ x b) P
        = ∫ x, L.typeI b * δ x b ∂P := by rw [testPower_def, integral_const_mul]
      _ ≤ ∫ x, eValueOfTest L δ x ∂P := integral_mono_ae hint hE.integrable hle
      _ ≤ 1 := hE.integral_le_one
  have hpos := L.typeI_pos b
  have hmul : L.typeI b * (L.typeI b)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
  nlinarith

end TypeIRisk

/-! ### Adversaries, type-II risk, $\Gamma$-admissibility, and G-admissibility -/

section Adversaries

/-- The class $\mathbf{C}$ of constant adversaries $B : \mathcal{X} \to \mathcal{B}$. -/
def constAdversaries (𝒳 ℬ : Type*) : Set (𝒳 → ℬ) :=
  {B | ∃ b : ℬ, B = fun _ ↦ b}

/-- Definitional expansion of `constAdversaries`. -/
lemma constAdversaries_def (𝒳 ℬ : Type*) :
    constAdversaries 𝒳 ℬ = {B | ∃ b : ℬ, B = fun _ ↦ b} :=
  (rfl)

/-- Membership characterization for `constAdversaries`. -/
@[simp]
lemma mem_constAdversaries_iff {𝒳 ℬ : Type*} {B : 𝒳 → ℬ} :
    B ∈ constAdversaries 𝒳 ℬ ↔ ∃ b : ℬ, B = fun _ ↦ b :=
  (Iff.rfl)

/-- Every constant function belongs to `constAdversaries`. -/
lemma const_mem_constAdversaries {𝒳 ℬ : Type*} (b : ℬ) :
    (fun _ : 𝒳 ↦ b) ∈ constAdversaries 𝒳 ℬ :=
  ⟨b, rfl⟩

/-- The class $\mathbf{U}$ of all measurable adversaries $B : \mathcal{X} \to \mathcal{B}$. -/
def allAdversaries (𝒳 ℬ : Type*) [MeasurableSpace 𝒳] [MeasurableSpace ℬ] : Set (𝒳 → ℬ) :=
  {B | Measurable B}

/-- Definitional expansion of `allAdversaries`. -/
lemma allAdversaries_def (𝒳 ℬ : Type*) [MeasurableSpace 𝒳] [MeasurableSpace ℬ] :
    allAdversaries 𝒳 ℬ = {B | Measurable B} :=
  (rfl)

/-- Membership characterization for `allAdversaries`. -/
@[simp]
lemma mem_allAdversaries_iff {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace ℬ] {B : 𝒳 → ℬ} :
    B ∈ allAdversaries 𝒳 ℬ ↔ Measurable B :=
  (Iff.rfl)

/-- Every constant adversary is measurable, hence $\mathbf{C} \subseteq \mathbf{U}$. -/
lemma constAdversaries_subset_allAdversaries {𝒳 ℬ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace ℬ] :
    constAdversaries 𝒳 ℬ ⊆ allAdversaries 𝒳 ℬ := by
  rintro B ⟨b, rfl⟩
  exact measurable_const

end Adversaries

section Admissibility

variable {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] [Preorder ℬ]

/-- Expected type-II risk $\mathbb{E}_Q[L_{B(X)}(1, \delta(X, B(X)))]$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def typeIIRisk (Q : Measure 𝒳) (L : LossFamily ℬ) (δ : 𝒳 → ℬ → ℝ)
    (B : 𝒳 → ℬ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (L.typeII (B x) * (1 - δ x (B x))) ∂Q

/-- Definitional expansion of `typeIIRisk`. -/
lemma typeIIRisk_def (Q : Measure 𝒳) (L : LossFamily ℬ) (δ : 𝒳 → ℬ → ℝ) (B : 𝒳 → ℬ) :
    typeIIRisk Q L δ B = ∫⁻ x, ENNReal.ofReal (L.typeII (B x) * (1 - δ x (B x))) ∂Q :=
  (rfl)

/-- For a constant adversary $B \equiv b$ and finite measure $Q$, type-II risk equals
`ENNReal.ofReal (L.typeII b * (Q.real univ - testPower (δ · b) Q))`. -/
lemma typeIIRisk_const (Q : Measure 𝒳) [IsFiniteMeasure Q] (L : LossFamily ℬ)
    {δ : 𝒳 → ℬ → ℝ} (hδ : IsTestFamily δ) (b : ℬ) :
    typeIIRisk Q L δ (fun _ ↦ b) =
      ENNReal.ofReal (L.typeII b * (Q.real Set.univ - testPower (fun x ↦ δ x b) Q)) := by
  have hint1 : Integrable (fun _ : 𝒳 ↦ (1 : ℝ)) Q := integrable_const 1
  have hintδ : Integrable (fun x ↦ δ x b) Q := (hδ b).integrable Q
  have hint : Integrable (fun x ↦ L.typeII b * (1 - δ x b)) Q :=
    (hint1.sub hintδ).const_mul (L.typeII b)
  have hnn : 0 ≤ᵐ[Q] fun x ↦ L.typeII b * (1 - δ x b) :=
    Eventually.of_forall fun x ↦ mul_nonneg (L.typeII_nonneg b) (sub_nonneg.mpr (hδ.le_one x b))
  rw [typeIIRisk_def, ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [integral_const_mul, integral_sub hint1 hintδ, integral_const, smul_eq_mul, mul_one,
    testPower_def]

/-- For a constant adversary $B \equiv b$, comparing type-II risks is equivalent to comparing
powers `testPower (· b) Q`. -/
lemma typeIIRisk_const_le_iff (Q : Measure 𝒳) [IsFiniteMeasure Q] (L : LossFamily ℬ)
    {φ δ : 𝒳 → ℬ → ℝ} (hφ : IsTestFamily φ) (hδ : IsTestFamily δ) (b : ℬ) :
    typeIIRisk Q L φ (fun _ ↦ b) ≤ typeIIRisk Q L δ (fun _ ↦ b) ↔
      testPower (fun x ↦ δ x b) Q ≤ testPower (fun x ↦ φ x b) Q := by
  rw [typeIIRisk_const Q L hφ b, typeIIRisk_const Q L hδ b]
  have hnnδ : 0 ≤ L.typeII b * (Q.real Set.univ - testPower (fun x ↦ δ x b) Q) := by
    refine mul_nonneg (L.typeII_nonneg b) ?_
    rw [sub_nonneg, testPower_def, ← mul_one (Q.real Set.univ), ← smul_eq_mul, ← integral_const]
    exact integral_mono ((hδ b).integrable Q) (integrable_const 1) (fun x ↦ hδ.le_one x b)
  rw [ENNReal.ofReal_le_ofReal_iff hnnδ]
  have hpos := L.typeII_pos b
  constructor <;> intro h <;> nlinarith

/-- Strict comparison of type-II risks on a constant adversary $B \equiv b$. -/
lemma typeIIRisk_const_lt_iff (Q : Measure 𝒳) [IsFiniteMeasure Q] (L : LossFamily ℬ)
    {φ δ : 𝒳 → ℬ → ℝ} (hφ : IsTestFamily φ) (hδ : IsTestFamily δ) (b : ℬ) :
    typeIIRisk Q L φ (fun _ ↦ b) < typeIIRisk Q L δ (fun _ ↦ b) ↔
      testPower (fun x ↦ δ x b) Q < testPower (fun x ↦ φ x b) Q := by
  rw [lt_iff_not_ge, typeIIRisk_const_le_iff Q L hδ hφ b, not_le]

/-- Weak preference of $\phi$ over $\delta$ relative to adversary class $\Gamma$: $\phi$ is
type-I risk safe for `Pset` and has no larger type-II risk than $\delta$ for every
$Q \in \mathrm{Qset}$ and $B \in \Gamma$. -/
def IsWeaklyPreferable (Pset Qset : Set (Measure 𝒳)) (L : LossFamily ℬ) (Γ : Set (𝒳 → ℬ))
    (φ δ : 𝒳 → ℬ → ℝ) : Prop :=
  IsTypeIRiskSafe Pset L φ ∧ ∀ Q ∈ Qset, ∀ B ∈ Γ, typeIIRisk Q L φ B ≤ typeIIRisk Q L δ B

/-- Definitional expansion of `IsWeaklyPreferable`. -/
lemma isWeaklyPreferable_def (Pset Qset : Set (Measure 𝒳)) (L : LossFamily ℬ) (Γ : Set (𝒳 → ℬ))
    (φ δ : 𝒳 → ℬ → ℝ) :
    IsWeaklyPreferable Pset Qset L Γ φ δ =
      (IsTypeIRiskSafe Pset L φ ∧ ∀ Q ∈ Qset, ∀ B ∈ Γ, typeIIRisk Q L φ B ≤ typeIIRisk Q L δ B) :=
  (rfl)

/-- Equivalence characterization of `IsWeaklyPreferable`. -/
@[simp]
lemma isWeaklyPreferable_iff {Pset Qset : Set (Measure 𝒳)} {L : LossFamily ℬ} {Γ : Set (𝒳 → ℬ)}
    {φ δ : 𝒳 → ℬ → ℝ} :
    IsWeaklyPreferable Pset Qset L Γ φ δ ↔
      IsTypeIRiskSafe Pset L φ ∧ ∀ Q ∈ Qset, ∀ B ∈ Γ, typeIIRisk Q L φ B ≤ typeIIRisk Q L δ B :=
  (Iff.rfl)

/-- Strict preference of $\phi$ over $\delta$ relative to $\Gamma$. -/
def IsStrictlyPreferable (Pset Qset : Set (Measure 𝒳)) (L : LossFamily ℬ) (Γ : Set (𝒳 → ℬ))
    (φ δ : 𝒳 → ℬ → ℝ) : Prop :=
  IsWeaklyPreferable Pset Qset L Γ φ δ ∧
    ∃ Q ∈ Qset, ∃ B ∈ Γ, typeIIRisk Q L φ B < typeIIRisk Q L δ B

/-- Definitional expansion of `IsStrictlyPreferable`. -/
lemma isStrictlyPreferable_def (Pset Qset : Set (Measure 𝒳)) (L : LossFamily ℬ) (Γ : Set (𝒳 → ℬ))
    (φ δ : 𝒳 → ℬ → ℝ) :
    IsStrictlyPreferable Pset Qset L Γ φ δ =
      (IsWeaklyPreferable Pset Qset L Γ φ δ ∧
        ∃ Q ∈ Qset, ∃ B ∈ Γ, typeIIRisk Q L φ B < typeIIRisk Q L δ B) :=
  (rfl)

/-- Equivalence characterization of `IsStrictlyPreferable`. -/
@[simp]
lemma isStrictlyPreferable_iff {Pset Qset : Set (Measure 𝒳)} {L : LossFamily ℬ} {Γ : Set (𝒳 → ℬ)}
    {φ δ : 𝒳 → ℬ → ℝ} :
    IsStrictlyPreferable Pset Qset L Γ φ δ ↔
      IsWeaklyPreferable Pset Qset L Γ φ δ ∧
        ∃ Q ∈ Qset, ∃ B ∈ Γ, typeIIRisk Q L φ B < typeIIRisk Q L δ B :=
  (Iff.rfl)

/-- $\Gamma$-admissibility for (possibly randomized) test families: $\delta$ is type-I risk safe
and no type-I risk safe test family $\phi$ is strictly preferable to $\delta$ relative to
$\Gamma$. -/
def IsGammaAdmissible (Pset Qset : Set (Measure 𝒳)) (L : LossFamily ℬ) (Γ : Set (𝒳 → ℬ))
    (δ : 𝒳 → ℬ → ℝ) : Prop :=
  IsTypeIRiskSafe Pset L δ ∧ ¬∃ φ, IsStrictlyPreferable Pset Qset L Γ φ δ

/-- Definitional expansion of `IsGammaAdmissible`. -/
lemma isGammaAdmissible_def (Pset Qset : Set (Measure 𝒳)) (L : LossFamily ℬ) (Γ : Set (𝒳 → ℬ))
    (δ : 𝒳 → ℬ → ℝ) :
    IsGammaAdmissible Pset Qset L Γ δ =
      (IsTypeIRiskSafe Pset L δ ∧ ¬∃ φ, IsStrictlyPreferable Pset Qset L Γ φ δ) :=
  (rfl)

/-- Equivalence characterization of `IsGammaAdmissible`. -/
@[simp]
lemma isGammaAdmissible_iff {Pset Qset : Set (Measure 𝒳)} {L : LossFamily ℬ} {Γ : Set (𝒳 → ℬ)}
    {δ : 𝒳 → ℬ → ℝ} :
    IsGammaAdmissible Pset Qset L Γ δ ↔
      IsTypeIRiskSafe Pset L δ ∧ ¬∃ φ, IsStrictlyPreferable Pset Qset L Γ φ δ :=
  (Iff.rfl)

/-- Alternative characterization of $\Gamma$-admissibility: every weakly preferable test family
attains equal type-II risk on all $Q \in \mathrm{Qset}$ and $B \in \Gamma$. -/
lemma isGammaAdmissible_iff_forall_weaklyPreferable {Pset Qset : Set (Measure 𝒳)}
    {L : LossFamily ℬ} {Γ : Set (𝒳 → ℬ)} {δ : 𝒳 → ℬ → ℝ} :
    IsGammaAdmissible Pset Qset L Γ δ ↔
      IsTypeIRiskSafe Pset L δ ∧
        ∀ φ, IsWeaklyPreferable Pset Qset L Γ φ δ →
          ∀ Q ∈ Qset, ∀ B ∈ Γ, typeIIRisk Q L φ B = typeIIRisk Q L δ B := by
  constructor
  · rintro ⟨hsafe, hnot⟩
    refine ⟨hsafe, fun φ hweak Q hQ B hB ↦ ?_⟩
    exact le_antisymm (hweak.2 Q hQ B hB) (not_lt.mp fun hlt ↦ hnot ⟨φ, hweak, Q, hQ, B, hB, hlt⟩)
  · rintro ⟨hsafe, heq⟩
    refine ⟨hsafe, ?_⟩
    rintro ⟨φ, hweak, Q, hQ, B, hB, hlt⟩
    exact hlt.ne (heq φ hweak Q hQ B hB)

/-- $\Gamma$-admissibility restricted to binary test families: $\varphi$ is a type-I risk safe
binary test family and no type-I risk safe binary test family $\psi$ is strictly preferable to
$\varphi$ relative to $\Gamma$. -/
def IsBinaryGammaAdmissible (Pset Qset : Set (Measure 𝒳)) (L : LossFamily ℬ) (Γ : Set (𝒳 → ℬ))
    (φ : 𝒳 → ℬ → ℝ) : Prop :=
  IsBinaryTestFamily φ ∧ IsTypeIRiskSafe Pset L φ ∧
    ¬∃ ψ, IsBinaryTestFamily ψ ∧ IsStrictlyPreferable Pset Qset L Γ ψ φ

/-- Definitional expansion of `IsBinaryGammaAdmissible`. -/
lemma isBinaryGammaAdmissible_def (Pset Qset : Set (Measure 𝒳)) (L : LossFamily ℬ)
    (Γ : Set (𝒳 → ℬ)) (φ : 𝒳 → ℬ → ℝ) :
    IsBinaryGammaAdmissible Pset Qset L Γ φ =
      (IsBinaryTestFamily φ ∧ IsTypeIRiskSafe Pset L φ ∧
        ¬∃ ψ, IsBinaryTestFamily ψ ∧ IsStrictlyPreferable Pset Qset L Γ ψ φ) :=
  (rfl)

/-- Equivalence characterization of `IsBinaryGammaAdmissible`. -/
@[simp]
lemma isBinaryGammaAdmissible_iff {Pset Qset : Set (Measure 𝒳)} {L : LossFamily ℬ}
    {Γ : Set (𝒳 → ℬ)} {φ : 𝒳 → ℬ → ℝ} :
    IsBinaryGammaAdmissible Pset Qset L Γ φ ↔
      IsBinaryTestFamily φ ∧ IsTypeIRiskSafe Pset L φ ∧
        ¬∃ ψ, IsBinaryTestFamily ψ ∧ IsStrictlyPreferable Pset Qset L Γ ψ φ :=
  (Iff.rfl)

/-- Alternative characterization of binary $\Gamma$-admissibility via weak preference. -/
lemma isBinaryGammaAdmissible_iff_forall_weaklyPreferable {Pset Qset : Set (Measure 𝒳)}
    {L : LossFamily ℬ} {Γ : Set (𝒳 → ℬ)} {φ : 𝒳 → ℬ → ℝ} :
    IsBinaryGammaAdmissible Pset Qset L Γ φ ↔
      IsBinaryTestFamily φ ∧ IsTypeIRiskSafe Pset L φ ∧
        ∀ ψ, IsBinaryTestFamily ψ → IsWeaklyPreferable Pset Qset L Γ ψ φ →
          ∀ Q ∈ Qset, ∀ B ∈ Γ, typeIIRisk Q L ψ B = typeIIRisk Q L φ B := by
  constructor
  · rintro ⟨hbin, hsafe, hnot⟩
    refine ⟨hbin, hsafe, fun ψ hψbin hweak Q hQ B hB ↦ ?_⟩
    exact le_antisymm (hweak.2 Q hQ B hB)
      (not_lt.mp fun hlt ↦ hnot ⟨ψ, hψbin, hweak, Q, hQ, B, hB, hlt⟩)
  · rintro ⟨hbin, hsafe, heq⟩
    refine ⟨hbin, hsafe, ?_⟩
    rintro ⟨ψ, hψbin, hweak, Q, hQ, B, hB, hlt⟩
    exact hlt.ne (heq ψ hψbin hweak Q hQ B hB)

/-- Grünwald's G-admissibility (Appendix B): $\delta$ is type-I risk safe and no type-I risk safe
$\phi$ has type-II loss at most that of $\delta$ $Q$-a.s. for all $b, Q$ with strict inequality on
a positive-measure set for some $b_0, Q_0$. -/
def IsGAdmissible (Pset Qset : Set (Measure 𝒳)) (L : LossFamily ℬ) (δ : 𝒳 → ℬ → ℝ) : Prop :=
  IsTypeIRiskSafe Pset L δ ∧
    ¬∃ φ, IsTypeIRiskSafe Pset L φ ∧
      (∀ Q ∈ Qset, ∀ b : ℬ,
        ∀ᵐ x ∂Q, expectedTypeIILoss L b (φ x b) ≤ expectedTypeIILoss L b (δ x b)) ∧
      ∃ Q ∈ Qset, ∃ b : ℬ,
        0 < Q {x | expectedTypeIILoss L b (φ x b) < expectedTypeIILoss L b (δ x b)}

/-- Definitional expansion of `IsGAdmissible`. -/
lemma isGAdmissible_def (Pset Qset : Set (Measure 𝒳)) (L : LossFamily ℬ) (δ : 𝒳 → ℬ → ℝ) :
    IsGAdmissible Pset Qset L δ =
      (IsTypeIRiskSafe Pset L δ ∧
        ¬∃ φ, IsTypeIRiskSafe Pset L φ ∧
          (∀ Q ∈ Qset, ∀ b : ℬ,
            ∀ᵐ x ∂Q, expectedTypeIILoss L b (φ x b) ≤ expectedTypeIILoss L b (δ x b)) ∧
          ∃ Q ∈ Qset, ∃ b : ℬ,
            0 < Q {x | expectedTypeIILoss L b (φ x b) < expectedTypeIILoss L b (δ x b)}) :=
  (rfl)

end Admissibility

end Papers.arxiv_2508_00770

end
