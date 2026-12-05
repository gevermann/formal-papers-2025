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

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Papers.arxiv_2508_00770.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm

/-!
# Canonical Post-Hoc Test Families, Compatibility, Likelihood Ratios, and Loss Conditions

This module defines sharp e-variables, canonical randomized and binary test families associated
to e-variables, compatibility (together with left-closure and topological closure variants),
likelihood ratios, monotonicity in the likelihood ratio, decision curves, minimal decision curves,
and the asymptotic/density loss conditions `(C1)` and `(C2)` from Chugg, Lardy, Ramdas, and
Grünwald (`arXiv:2508.00770`).

## Main declarations

- `Papers.arxiv_2508_00770.IsSharpEVariable`: sharp e-variables ($\mathbb{E}_P[E] = 1$).
- `Papers.arxiv_2508_00770.randomizedTestOfE`, `Papers.arxiv_2508_00770.binaryTestOfE`,
  `Papers.arxiv_2508_00770.IsCanonicalRandomized`,
  `Papers.arxiv_2508_00770.IsCanonicalBinary`: bidirectional e-variable / test family maps.
- `Papers.arxiv_2508_00770.IsCompatible`, `Papers.arxiv_2508_00770.lossSpanLeftClosure`,
  `Papers.arxiv_2508_00770.IsLeftClosureCompatible`,
  `Papers.arxiv_2508_00770.IsClosureCompatible`: compatibility notions with $\mathcal{L}$.
- `Papers.arxiv_2508_00770.likelihoodRatio`, `Papers.arxiv_2508_00770.IsIncreasingInLR`,
  `Papers.arxiv_2508_00770.IsStrictlyIncreasingInLR`,
  `Papers.arxiv_2508_00770.IsDecisionCurve`, `Papers.arxiv_2508_00770.QStrictlyDominates`,
  `Papers.arxiv_2508_00770.HasMinimalDecisionCurve`: likelihood-ratio monotonicity and binary
  decision curves.
- `Papers.arxiv_2508_00770.SatisfiesC1`, `Papers.arxiv_2508_00770.SatisfiesC2`: loss
  conditions `(C1)` and `(C2)`.

## Source correspondence

Source files: `body.tex`,
`appendix.tex` (`arXiv:2508.00770`).

- Section 2.2: `IsSharpEVariable`, `likelihoodRatio`.
- Section 4: `IsCompatible`,
  `IsCanonicalRandomized`, `randomizedTestOfE`, `IsCanonicalBinary`,
  `binaryTestOfE`.
- Section 5: `SatisfiesC1`, `SatisfiesC2`, `IsIncreasingInLR`, `IsDecisionCurve`,
  `QStrictlyDominates`, `HasMinimalDecisionCurve`.

## Formalization notes

See `README.md#formalization-notes` for compatibility closure notes and likelihood-ratio
monotonicity on discrete tie-sets.
-/

public section

namespace Papers.arxiv_2508_00770

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### Sharp e-variables and canonical test families -/

section SharpEVariable

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- An e-variable $E$ for $P$ is *sharp* if $\mathbb{E}_P[E] = 1$. -/
def IsSharpEVariable (E : 𝒳 → ℝ) (P : Measure 𝒳) : Prop :=
  IsEVariable E P ∧ ∫ x, E x ∂P = 1

/-- Definitional expansion of `IsSharpEVariable`. -/
lemma isSharpEVariable_def (E : 𝒳 → ℝ) (P : Measure 𝒳) :
    IsSharpEVariable E P = (IsEVariable E P ∧ ∫ x, E x ∂P = 1) :=
  (rfl)

/-- Equivalence characterization of `IsSharpEVariable`. -/
@[simp]
lemma isSharpEVariable_iff {E : 𝒳 → ℝ} {P : Measure 𝒳} :
    IsSharpEVariable E P ↔ IsEVariable E P ∧ ∫ x, E x ∂P = 1 :=
  (Iff.rfl)

end SharpEVariable

section CanonicalTests

variable {𝒳 ℬ : Type*} [Preorder ℬ]

/-- Randomized test family $\delta_E(x, b) = \min\{1, \max(0, E(x)) / L_b(0, 1)\}$ induced by
$E$. -/
noncomputable def randomizedTestOfE (L : LossFamily ℬ) (E : 𝒳 → ℝ) (x : 𝒳) (b : ℬ) : ℝ :=
  min 1 (max 0 (E x) / L.typeI b)

/-- Definitional expansion of `randomizedTestOfE`. -/
lemma randomizedTestOfE_def (L : LossFamily ℬ) (E : 𝒳 → ℝ) (x : 𝒳) (b : ℬ) :
    randomizedTestOfE L E x b = min 1 (max 0 (E x) / L.typeI b) :=
  (rfl)

/-- For nonnegative $E(x) \ge 0$, `randomizedTestOfE` equals `min 1 (E x / L.typeI b)`. -/
lemma randomizedTestOfE_of_nonneg (L : LossFamily ℬ) {E : 𝒳 → ℝ} {x : 𝒳} (hx : 0 ≤ E x) (b : ℬ) :
    randomizedTestOfE L E x b = min 1 (E x / L.typeI b) := by
  simp [randomizedTestOfE_def, max_eq_right hx]

/-- `randomizedTestOfE L E` is a valid test family whenever `E` is measurable. -/
lemma isTestFamily_randomizedTestOfE [MeasurableSpace 𝒳] (L : LossFamily ℬ) {E : 𝒳 → ℝ}
    (hE : Measurable E) :
    IsTestFamily (randomizedTestOfE L E) := by
  rw [isTestFamily_iff]
  intro b
  rw [isRandomizedTest_iff]
  refine ⟨measurable_const.min ((measurable_const.max hE).div_const (L.typeI b)), fun x ↦ ⟨?_, ?_⟩⟩
  · exact le_min zero_le_one (div_nonneg (le_max_left 0 (E x)) (L.typeI_nonneg b))
  · exact min_le_left 1 _

/-- Binary test family $\varphi_E(x, b) = \mathbf{1}\{L_b(0, 1) \le E(x)\}$ induced by $E$. -/
noncomputable def binaryTestOfE (L : LossFamily ℬ) (E : 𝒳 → ℝ) (x : 𝒳) (b : ℬ) : ℝ :=
  if L.typeI b ≤ E x then 1 else 0

/-- Definitional expansion of `binaryTestOfE`. -/
lemma binaryTestOfE_def (L : LossFamily ℬ) (E : 𝒳 → ℝ) (x : 𝒳) (b : ℬ) :
    binaryTestOfE L E x b = if L.typeI b ≤ E x then 1 else 0 :=
  (rfl)

/-- `binaryTestOfE L E` is a valid binary test family whenever `E` is measurable. -/
lemma isBinaryTestFamily_binaryTestOfE [MeasurableSpace 𝒳] (L : LossFamily ℬ) {E : 𝒳 → ℝ}
    (hE : Measurable E) :
    IsBinaryTestFamily (binaryTestOfE L E) := by
  rw [isBinaryTestFamily_iff, isTestFamily_iff]
  refine ⟨fun b ↦ isRandomizedTest_iff.mpr ⟨?_, fun x ↦ ?_⟩, fun x b ↦ ?_⟩
  · exact measurable_const.ite (measurableSet_le measurable_const hE) measurable_const
  · rw [binaryTestOfE_def]
    split_ifs <;> simp
  · rw [binaryTestOfE_def]
    split_ifs <;> simp

/-- A randomized test family $\delta$ is *canonical* under $P$ if for every $b \in \mathcal{B}$,
$\delta(X, b) = \min\{1, E_\delta(X) / L_b(0, 1)\}$ $P$-almost surely. -/
def IsCanonicalRandomized [MeasurableSpace 𝒳] (P : Measure 𝒳) (L : LossFamily ℬ)
    (δ : 𝒳 → ℬ → ℝ) : Prop :=
  ∀ b : ℬ, ∀ᵐ x ∂P, δ x b = min 1 (eValueOfTest L δ x / L.typeI b)

/-- Definitional expansion of `IsCanonicalRandomized`. -/
lemma isCanonicalRandomized_def [MeasurableSpace 𝒳] (P : Measure 𝒳) (L : LossFamily ℬ)
    (δ : 𝒳 → ℬ → ℝ) :
    IsCanonicalRandomized P L δ =
      ∀ b : ℬ, ∀ᵐ x ∂P, δ x b = min 1 (eValueOfTest L δ x / L.typeI b) :=
  (rfl)

/-- Equivalence characterization of `IsCanonicalRandomized`. -/
@[simp]
lemma isCanonicalRandomized_iff [MeasurableSpace 𝒳] {P : Measure 𝒳} {L : LossFamily ℬ}
    {δ : 𝒳 → ℬ → ℝ} :
    IsCanonicalRandomized P L δ ↔
      ∀ b : ℬ, ∀ᵐ x ∂P, δ x b = min 1 (eValueOfTest L δ x / L.typeI b) :=
  (Iff.rfl)

/-- A binary test family $\varphi$ is *canonical* under $P$ if for every $b \in \mathcal{B}$,
$\varphi(X, b) = \mathbf{1}\{L_b(0, 1) \le E_\varphi(X)\}$ $P$-almost surely. -/
def IsCanonicalBinary [MeasurableSpace 𝒳] (P : Measure 𝒳) (L : LossFamily ℬ)
    (φ : 𝒳 → ℬ → ℝ) : Prop :=
  ∀ b : ℬ, ∀ᵐ x ∂P, φ x b = if L.typeI b ≤ eValueOfTest L φ x then 1 else 0

/-- Definitional expansion of `IsCanonicalBinary`. -/
lemma isCanonicalBinary_def [MeasurableSpace 𝒳] (P : Measure 𝒳) (L : LossFamily ℬ)
    (φ : 𝒳 → ℬ → ℝ) :
    IsCanonicalBinary P L φ =
      ∀ b : ℬ, ∀ᵐ x ∂P, φ x b = if L.typeI b ≤ eValueOfTest L φ x then 1 else 0 :=
  (rfl)

/-- Equivalence characterization of `IsCanonicalBinary`. -/
@[simp]
lemma isCanonicalBinary_iff [MeasurableSpace 𝒳] {P : Measure 𝒳} {L : LossFamily ℬ}
    {φ : 𝒳 → ℬ → ℝ} :
    IsCanonicalBinary P L φ ↔
      ∀ b : ℬ, ∀ᵐ x ∂P, φ x b = if L.typeI b ≤ eValueOfTest L φ x then 1 else 0 :=
  (Iff.rfl)

/-! ### Compatibility with the loss span -/

/-- Compatibility of an e-variable $E$ with $\mathcal{L}$ (Definition 4.4):
$E(X) \in \mathcal{L} \cup \{0\}$ $P$-almost surely. -/
def IsCompatible [MeasurableSpace 𝒳] (P : Measure 𝒳) (L : LossFamily ℬ) (E : 𝒳 → ℝ) : Prop :=
  ∀ᵐ x ∂P, E x ∈ lossSpan L ∪ {0}

/-- Definitional expansion of `IsCompatible`. -/
lemma isCompatible_def [MeasurableSpace 𝒳] (P : Measure 𝒳) (L : LossFamily ℬ) (E : 𝒳 → ℝ) :
    IsCompatible P L E = ∀ᵐ x ∂P, E x ∈ lossSpan L ∪ {0} :=
  (rfl)

/-- Equivalence characterization of `IsCompatible`. -/
@[simp]
lemma isCompatible_iff [MeasurableSpace 𝒳] {P : Measure 𝒳} {L : LossFamily ℬ} {E : 𝒳 → ℝ} :
    IsCompatible P L E ↔ ∀ᵐ x ∂P, E x ∈ lossSpan L ∪ {0} :=
  (Iff.rfl)

/-- Left-closure $\mathcal{L}^-$ of $\mathcal{L} \cup \{0\}$: nonnegative reals equal to the
supremum of elements of $\mathcal{L} \cup \{0\}$ at most $v$. -/
def lossSpanLeftClosure (L : LossFamily ℬ) : Set ℝ :=
  {v : ℝ | 0 ≤ v ∧ (v = 0 ∨ ∀ ε > 0, ∃ b : ℬ, v - ε < L.typeI b ∧ L.typeI b ≤ v)}

/-- Definitional expansion of `lossSpanLeftClosure`. -/
lemma lossSpanLeftClosure_def (L : LossFamily ℬ) :
    lossSpanLeftClosure L =
      {v : ℝ | 0 ≤ v ∧ (v = 0 ∨ ∀ ε > 0, ∃ b : ℬ, v - ε < L.typeI b ∧ L.typeI b ≤ v)} :=
  (rfl)

/-- Membership in `lossSpanLeftClosure`. -/
@[simp]
lemma mem_lossSpanLeftClosure_iff {L : LossFamily ℬ} {v : ℝ} :
    v ∈ lossSpanLeftClosure L ↔
      0 ≤ v ∧ (v = 0 ∨ ∀ ε > 0, ∃ b : ℬ, v - ε < L.typeI b ∧ L.typeI b ≤ v) :=
  (Iff.rfl)

/-- Every element of $\mathcal{L} \cup \{0\}$ belongs to `lossSpanLeftClosure L`. -/
lemma lossSpan_union_zero_subset_leftClosure (L : LossFamily ℬ) :
    lossSpan L ∪ {0} ⊆ lossSpanLeftClosure L := by
  rintro v (hv | rfl)
  · obtain ⟨b, rfl⟩ := mem_lossSpan_iff.mp hv
    exact ⟨L.typeI_nonneg b, Or.inr fun ε hε ↦ ⟨b, by linarith, le_rfl⟩⟩
  · exact ⟨le_rfl, Or.inl rfl⟩

/-- Every element of `lossSpanLeftClosure L` belongs to `closure (lossSpan L) ∪ {0}`. -/
lemma lossSpanLeftClosure_subset_closure_union_zero (L : LossFamily ℬ) :
    lossSpanLeftClosure L ⊆ closure (lossSpan L) ∪ {0} := by
  rintro v ⟨_, rfl | h⟩
  · exact Or.inr rfl
  · left
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨b, h1, h2⟩ := h ε hε
    refine ⟨L.typeI b, mem_lossSpan_iff.mpr ⟨b, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h2)]
    linarith

/-- Left-closure compatibility: $E(X) \in \mathcal{L}^-$ $P$-almost surely, which is the exact
condition for $E_{\varphi_E} = E$ $P$-a.s. -/
def IsLeftClosureCompatible [MeasurableSpace 𝒳] (P : Measure 𝒳) (L : LossFamily ℬ)
    (E : 𝒳 → ℝ) : Prop :=
  ∀ᵐ x ∂P, E x ∈ lossSpanLeftClosure L

/-- Definitional expansion of `IsLeftClosureCompatible`. -/
lemma isLeftClosureCompatible_def [MeasurableSpace 𝒳] (P : Measure 𝒳) (L : LossFamily ℬ)
    (E : 𝒳 → ℝ) :
    IsLeftClosureCompatible P L E = ∀ᵐ x ∂P, E x ∈ lossSpanLeftClosure L :=
  (rfl)

/-- Compatibility implies left-closure compatibility. -/
lemma IsCompatible.isLeftClosureCompatible [MeasurableSpace 𝒳] {P : Measure 𝒳} {L : LossFamily ℬ}
    {E : 𝒳 → ℝ} (h : IsCompatible P L E) : IsLeftClosureCompatible P L E :=
  h.mono fun _ hx ↦ lossSpan_union_zero_subset_leftClosure L hx

/-- Closure compatibility: $E(X) \in \overline{\mathcal{L}} \cup \{0\}$ $P$-almost surely. -/
def IsClosureCompatible [MeasurableSpace 𝒳] (P : Measure 𝒳) (L : LossFamily ℬ)
    (E : 𝒳 → ℝ) : Prop :=
  ∀ᵐ x ∂P, E x ∈ closure (lossSpan L) ∪ {0}

/-- Definitional expansion of `IsClosureCompatible`. -/
lemma isClosureCompatible_def [MeasurableSpace 𝒳] (P : Measure 𝒳) (L : LossFamily ℬ)
    (E : 𝒳 → ℝ) :
    IsClosureCompatible P L E = ∀ᵐ x ∂P, E x ∈ closure (lossSpan L) ∪ {0} :=
  (rfl)

/-- Left-closure compatibility implies closure compatibility. -/
lemma IsLeftClosureCompatible.isClosureCompatible [MeasurableSpace 𝒳] {P : Measure 𝒳}
    {L : LossFamily ℬ} {E : 𝒳 → ℝ} (h : IsLeftClosureCompatible P L E) :
    IsClosureCompatible P L E :=
  h.mono fun _ hx ↦ lossSpanLeftClosure_subset_closure_union_zero L hx

/-- When $\mathcal{L}$ is closed in $\mathbb{R}$, closure compatibility coincides with
compatibility. -/
lemma isClosureCompatible_iff_isCompatible [MeasurableSpace 𝒳] {P : Measure 𝒳} {L : LossFamily ℬ}
    {E : 𝒳 → ℝ} (hclosed : IsClosed (lossSpan L)) :
    IsClosureCompatible P L E ↔ IsCompatible P L E := by
  rw [isClosureCompatible_def, isCompatible_def, hclosed.closure_eq]

/-- When $\mathcal{L}$ is closed in $\mathbb{R}$, left-closure compatibility coincides with
compatibility. -/
lemma isLeftClosureCompatible_iff_isCompatible [MeasurableSpace 𝒳] {P : Measure 𝒳}
    {L : LossFamily ℬ} {E : 𝒳 → ℝ} (hclosed : IsClosed (lossSpan L)) :
    IsLeftClosureCompatible P L E ↔ IsCompatible P L E :=
  ⟨fun h ↦ (isClosureCompatible_iff_isCompatible hclosed).mp h.isClosureCompatible,
    IsCompatible.isLeftClosureCompatible⟩

/-- Exact formula for `eValueENNReal L (randomizedTestOfE L E) x` when `E x ≥ 0`. -/
lemma eValueENNReal_randomizedTestOfE {L : LossFamily ℬ} {E : 𝒳 → ℝ} {x : 𝒳} (hx : 0 ≤ E x) :
    eValueENNReal L (randomizedTestOfE L E) x = min (ENNReal.ofReal (E x)) (supTypeILoss L) := by
  rw [eValueENNReal_def, supTypeILoss_def]
  have hterm : ∀ b : ℬ,
      ENNReal.ofReal (L.typeI b * randomizedTestOfE L E x b) =
        min (ENNReal.ofReal (E x)) (ENNReal.ofReal (L.typeI b)) := fun b ↦ by
    rw [randomizedTestOfE_of_nonneg L hx b, mul_min_of_nonneg _ _ (L.typeI_nonneg b), mul_one,
      mul_div_cancel₀ _ (L.typeI_ne_zero b),
      Monotone.map_min (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h), min_comm]
  simp_rw [hterm]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun b ↦ le_min (min_le_left _ _)
      ((min_le_right _ _).trans (le_iSup (fun b' ↦ ENNReal.ofReal (L.typeI b')) b))
  · refine le_of_forall_lt fun c hc ↦ ?_
    have hc1 : c < ENNReal.ofReal (E x) := lt_of_lt_of_le hc (min_le_left _ _)
    have hc2 : c < ⨆ b : ℬ, ENNReal.ofReal (L.typeI b) := lt_of_lt_of_le hc (min_le_right _ _)
    obtain ⟨b, hb⟩ := lt_iSup_iff.mp hc2
    exact lt_iSup_iff.mpr ⟨b, lt_min hc1 hb⟩

/-- Exact formula for `eValueENNReal L (binaryTestOfE L E) x`. -/
lemma eValueENNReal_binaryTestOfE (L : LossFamily ℬ) (E : 𝒳 → ℝ) (x : 𝒳) :
    eValueENNReal L (binaryTestOfE L E) x =
      ⨆ b : ℬ, if L.typeI b ≤ E x then ENNReal.ofReal (L.typeI b) else 0 := by
  rw [eValueENNReal_def]
  refine iSup_congr fun b ↦ ?_
  rw [binaryTestOfE_def]
  split_ifs <;> simp

/-- `eValueENNReal L (binaryTestOfE L E) x ≤ ENNReal.ofReal (E x)` everywhere. -/
lemma eValueENNReal_binaryTestOfE_le (L : LossFamily ℬ) (E : 𝒳 → ℝ) (x : 𝒳) :
    eValueENNReal L (binaryTestOfE L E) x ≤ ENNReal.ofReal (E x) := by
  rw [eValueENNReal_binaryTestOfE]
  refine iSup_le fun b ↦ ?_
  split_ifs with h
  · exact ENNReal.ofReal_le_ofReal h
  · exact zero_le

/-- Pointwise identity `eValueENNReal L (binaryTestOfE L E) x = ENNReal.ofReal (E x)` iff
`E x ∈ lossSpanLeftClosure L` (for `E x ≥ 0`). -/
lemma eValueENNReal_binaryTestOfE_eq_iff {L : LossFamily ℬ} {E : 𝒳 → ℝ} {x : 𝒳} (hx : 0 ≤ E x) :
    eValueENNReal L (binaryTestOfE L E) x = ENNReal.ofReal (E x) ↔
      E x ∈ lossSpanLeftClosure L := by
  constructor
  · intro heq
    refine ⟨hx, ?_⟩
    by_cases h0 : E x = 0
    · exact Or.inl h0
    · right
      intro ε hε
      have hpos : 0 < E x := lt_of_le_of_ne hx (Ne.symm h0)
      have hlt : ENNReal.ofReal (E x - ε) < eValueENNReal L (binaryTestOfE L E) x := by
        rw [heq]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
      rw [eValueENNReal_binaryTestOfE, lt_iSup_iff] at hlt
      obtain ⟨b, hb⟩ := hlt
      split_ifs at hb with hle
      · exact ⟨b, (ENNReal.ofReal_lt_ofReal_iff (L.typeI_pos b)).mp hb, hle⟩
      · simp at hb
  · rintro ⟨_, h0 | h⟩
    · rw [h0, ENNReal.ofReal_zero]
      refine le_antisymm ?_ zero_le
      simpa [h0] using eValueENNReal_binaryTestOfE_le L E x
    · refine le_antisymm (eValueENNReal_binaryTestOfE_le L E x) ?_
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
      obtain ⟨b, h1, h2⟩ := h δ (NNReal.coe_pos.mpr hδ)
      have hle : ENNReal.ofReal (L.typeI b) ≤ eValueENNReal L (binaryTestOfE L E) x := by
        rw [eValueENNReal_binaryTestOfE]
        exact le_iSup_of_le b (by simp [h2])
      calc ENNReal.ofReal (E x)
          ≤ ENNReal.ofReal (L.typeI b + (δ : ℝ)) := ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal (L.typeI b) + (δ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (L.typeI_nonneg b) (NNReal.coe_nonneg δ),
            ENNReal.ofReal_coe_nnreal]
        _ ≤ eValueENNReal L (binaryTestOfE L E) x + δ := by gcongr

/-- `eValueENNReal L (randomizedTestOfE L E)` is measurable when `E` is measurable and
nonnegative. -/
lemma measurable_eValueENNReal_randomizedTestOfE [MeasurableSpace 𝒳] (L : LossFamily ℬ)
    {E : 𝒳 → ℝ} (hE : Measurable E) (hnn : ∀ x, 0 ≤ E x) :
    Measurable (eValueENNReal L (randomizedTestOfE L E)) := by
  have heq : eValueENNReal L (randomizedTestOfE L E) =
      fun x ↦ min (ENNReal.ofReal (E x)) (supTypeILoss L) :=
    funext fun x ↦ eValueENNReal_randomizedTestOfE (hnn x)
  rw [heq]
  exact (ENNReal.measurable_ofReal.comp hE).min measurable_const

/-- For any measurable e-variable `E` (nonnegative everywhere), `randomizedTestOfE L E` is
simple type-I risk safe. -/
lemma isSimpleTypeIRiskSafe_randomizedTestOfE [MeasurableSpace 𝒳] {P : Measure 𝒳}
    (L : LossFamily ℬ) {E : 𝒳 → ℝ} (hEm : Measurable E) (hnn : ∀ x, 0 ≤ E x)
    (hE : IsEVariable E P) :
    IsSimpleTypeIRiskSafe P L (randomizedTestOfE L E) := by
  rw [isSimpleTypeIRiskSafe_iff]
  refine ⟨isTestFamily_randomizedTestOfE L hEm,
    (measurable_eValueENNReal_randomizedTestOfE L hEm hnn).aemeasurable, ?_⟩
  calc typeIRisk P L (randomizedTestOfE L E)
      = ∫⁻ x, min (ENNReal.ofReal (E x)) (supTypeILoss L) ∂P := by
        rw [typeIRisk_def]
        exact lintegral_congr fun x ↦ eValueENNReal_randomizedTestOfE (hnn x)
    _ ≤ ∫⁻ x, ENNReal.ofReal (E x) ∂P := lintegral_mono fun _ ↦ min_le_left _ _
    _ = ENNReal.ofReal (∫ x, E x ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hE.integrable (Eventually.of_forall hnn)).symm
    _ ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hE.integral_le_one

/-- `eValueENNReal L (binaryTestOfE L E)` is measurable when `E` is measurable. -/
lemma measurable_eValueENNReal_binaryTestOfE [MeasurableSpace 𝒳] (L : LossFamily ℬ)
    {E : 𝒳 → ℝ} (hE : Measurable E) :
    Measurable (eValueENNReal L (binaryTestOfE L E)) := by
  have hmono : Monotone fun y : ℝ ↦
      ⨆ b : ℬ, if L.typeI b ≤ y then ENNReal.ofReal (L.typeI b) else 0 := by
    intro y₁ y₂ hy
    refine iSup_mono fun b ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hy) h2
    · exact zero_le
    · exact le_rfl
  have heq : eValueENNReal L (binaryTestOfE L E) =
      (fun y : ℝ ↦ ⨆ b : ℬ, if L.typeI b ≤ y then ENNReal.ofReal (L.typeI b) else 0) ∘ E :=
    funext fun x ↦ eValueENNReal_binaryTestOfE L E x
  rw [heq]
  exact hmono.measurable.comp hE

/-- For any measurable e-variable `E`, `binaryTestOfE L E` is simple type-I risk safe. -/
lemma isSimpleTypeIRiskSafe_binaryTestOfE [MeasurableSpace 𝒳] {P : Measure 𝒳} (L : LossFamily ℬ)
    {E : 𝒳 → ℝ} (hEm : Measurable E) (hE : IsEVariable E P) :
    IsSimpleTypeIRiskSafe P L (binaryTestOfE L E) := by
  rw [isSimpleTypeIRiskSafe_iff]
  refine ⟨(isBinaryTestFamily_binaryTestOfE L hEm).isTestFamily,
    (measurable_eValueENNReal_binaryTestOfE L hEm).aemeasurable, ?_⟩
  calc typeIRisk P L (binaryTestOfE L E)
      = ∫⁻ x, eValueENNReal L (binaryTestOfE L E) x ∂P := typeIRisk_def P L (binaryTestOfE L E)
    _ ≤ ∫⁻ x, ENNReal.ofReal (E x) ∂P :=
        lintegral_mono fun x ↦ eValueENNReal_binaryTestOfE_le L E x
    _ = ENNReal.ofReal (∫ x, E x ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hE.integrable hE.ae_nonneg).symm
    _ ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hE.integral_le_one

end CanonicalTests

/-! ### Likelihood ratios, monotonicity, decision curves, and conditions `(C1)`–`(C2)` -/

section LikelihoodRatio

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The likelihood ratio $\Lambda(x) = (\mathrm{d}Q/\mathrm{d}P)(x)$ as a real-valued function. -/
noncomputable def likelihoodRatio (P Q : Measure 𝒳) (x : 𝒳) : ℝ :=
  (Q.rnDeriv P x).toReal

/-- Definitional expansion of `likelihoodRatio`. -/
lemma likelihoodRatio_def (P Q : Measure 𝒳) (x : 𝒳) :
    likelihoodRatio P Q x = (Q.rnDeriv P x).toReal :=
  (rfl)

/-- `likelihoodRatio P Q` is always measurable. -/
lemma measurable_likelihoodRatio (P Q : Measure 𝒳) : Measurable (likelihoodRatio P Q) :=
  (Measure.measurable_rnDeriv Q P).ennreal_toReal

/-- `likelihoodRatio P Q` is everywhere nonnegative. -/
lemma likelihoodRatio_nonneg (P Q : Measure 𝒳) (x : 𝒳) : 0 ≤ likelihoodRatio P Q x :=
  ENNReal.toReal_nonneg

/-- For $Q \ll P$ with `SigmaFinite P` and `IsFiniteMeasure Q`,
$\int_s \Lambda\,\mathrm{d}P = Q(s).\mathrm{toReal}$. -/
lemma setIntegral_likelihoodRatio {P Q : Measure 𝒳} [SigmaFinite P] [IsFiniteMeasure Q]
    (hQP : Q ≪ P) {s : Set 𝒳} (hs : MeasurableSet s) :
    ∫ x in s, likelihoodRatio P Q x ∂P = Q.real s := by
  have hfin : ∀ᵐ x ∂P, Q.rnDeriv P x < ∞ :=
    (Measure.rnDeriv_ne_top Q P).mono fun _ hx ↦ hx.lt_top
  have heq : (fun x ↦ likelihoodRatio P Q x) = fun x ↦ (Q.rnDeriv P x).toReal := rfl
  rw [heq, integral_toReal (Measure.measurable_rnDeriv Q P).aemeasurable
    (ae_restrict_of_ae hfin), Measure.setLIntegral_rnDeriv' hQP hs, measureReal_def]

/-- Under $Q \ll P$, the likelihood ratio is a sharp e-variable for $P$. -/
lemma isSharpEVariable_likelihoodRatio {P Q : Measure 𝒳} [SigmaFinite P] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) : IsSharpEVariable (likelihoodRatio P Q) P := by
  have hint : Integrable (likelihoodRatio P Q) P := by
    refine ⟨(measurable_likelihoodRatio P Q).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (likelihoodRatio_nonneg P Q))]
    have hlt : ∫⁻ x, Q.rnDeriv P x ∂P < ∞ := by
      rw [Measure.lintegral_rnDeriv hQP]
      exact measure_lt_top Q Set.univ
    exact lt_of_le_of_lt (lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le) hlt
  have hInt : ∫ x, likelihoodRatio P Q x ∂P = 1 := by
    rw [← setIntegral_univ, setIntegral_likelihoodRatio hQP MeasurableSet.univ]
    simp [measureReal_def]
  exact ⟨isEVariable_iff.mpr ⟨hint, Eventually.of_forall (likelihoodRatio_nonneg P Q), hInt.le⟩,
    hInt⟩

/-- A function $f : \mathcal{X} \to \mathbb{R}$ is *strictly-inequality increasing* in $\Lambda$
$P$-a.s. if there is a $P$-full-measure measurable set $S$ on which
$\Lambda(x_1) < \Lambda(x_2) \implies f(x_1) \le f(x_2)$. -/
def IsStrictlyIncreasingInLR (P Q : Measure 𝒳) (f : 𝒳 → ℝ) : Prop :=
  ∃ S : Set 𝒳, MeasurableSet S ∧ P Sᶜ = 0 ∧
    ∀ x₁ ∈ S, ∀ x₂ ∈ S, likelihoodRatio P Q x₁ < likelihoodRatio P Q x₂ → f x₁ ≤ f x₂

/-- Definitional expansion of `IsStrictlyIncreasingInLR`. -/
lemma isStrictlyIncreasingInLR_def (P Q : Measure 𝒳) (f : 𝒳 → ℝ) :
    IsStrictlyIncreasingInLR P Q f =
      ∃ S : Set 𝒳, MeasurableSet S ∧ P Sᶜ = 0 ∧
        ∀ x₁ ∈ S, ∀ x₂ ∈ S, likelihoodRatio P Q x₁ < likelihoodRatio P Q x₂ → f x₁ ≤ f x₂ :=
  (rfl)

/-- A function $f : \mathcal{X} \to \mathbb{R}$ is an *increasing function of the likelihood ratio*
$P$-a.s. if there exists a $P$-full-measure measurable set $S$ on which
$\Lambda(x_1) \le \Lambda(x_2) \implies f(x_1) \le f(x_2)$. -/
def IsIncreasingInLR (P Q : Measure 𝒳) (f : 𝒳 → ℝ) : Prop :=
  ∃ S : Set 𝒳, MeasurableSet S ∧ P Sᶜ = 0 ∧
    ∀ x₁ ∈ S, ∀ x₂ ∈ S, likelihoodRatio P Q x₁ ≤ likelihoodRatio P Q x₂ → f x₁ ≤ f x₂

/-- Definitional expansion of `IsIncreasingInLR`. -/
lemma isIncreasingInLR_def (P Q : Measure 𝒳) (f : 𝒳 → ℝ) :
    IsIncreasingInLR P Q f =
      ∃ S : Set 𝒳, MeasurableSet S ∧ P Sᶜ = 0 ∧
        ∀ x₁ ∈ S, ∀ x₂ ∈ S, likelihoodRatio P Q x₁ ≤ likelihoodRatio P Q x₂ → f x₁ ≤ f x₂ :=
  (rfl)

/-- `IsIncreasingInLR` implies `IsStrictlyIncreasingInLR`. -/
lemma IsIncreasingInLR.isStrictlyIncreasingInLR {P Q : Measure 𝒳} {f : 𝒳 → ℝ}
    (h : IsIncreasingInLR P Q f) : IsStrictlyIncreasingInLR P Q f := by
  obtain ⟨S, hSm, hS0, hmono⟩ := h
  exact ⟨S, hSm, hS0, fun x₁ hx₁ x₂ hx₂ hlt ↦ hmono x₁ hx₁ x₂ hx₂ hlt.le⟩

end LikelihoodRatio

section DecisionCurvesAndConditions

variable {𝒳 ℬ : Type*}

/-- Decision curve $t_1$ *$Q$-strictly dominates* $t_2$ if $t_1 \le t_2$ everywhere and there
exists $b^* \in \mathcal{B}$ with $t_1(b^*) < t_2(b^*)$ and
$Q(\{x : t_1(b^*) \le \Lambda(x) < t_2(b^*)\}) > 0$. -/
def QStrictlyDominates [MeasurableSpace 𝒳] (P Q : Measure 𝒳) (t₁ t₂ : ℬ → ℝ≥0∞) : Prop :=
  (∀ b : ℬ, t₁ b ≤ t₂ b) ∧
    ∃ bStar : ℬ, t₁ bStar < t₂ bStar ∧
      0 < Q {x | t₁ bStar ≤ ENNReal.ofReal (likelihoodRatio P Q x) ∧
        ENNReal.ofReal (likelihoodRatio P Q x) < t₂ bStar}

/-- Definitional expansion of `QStrictlyDominates`. -/
lemma qStrictlyDominates_def [MeasurableSpace 𝒳] (P Q : Measure 𝒳) (t₁ t₂ : ℬ → ℝ≥0∞) :
    QStrictlyDominates P Q t₁ t₂ =
      ((∀ b : ℬ, t₁ b ≤ t₂ b) ∧
        ∃ bStar : ℬ, t₁ bStar < t₂ bStar ∧
          0 < Q {x | t₁ bStar ≤ ENNReal.ofReal (likelihoodRatio P Q x) ∧
            ENNReal.ofReal (likelihoodRatio P Q x) < t₂ bStar}) :=
  (rfl)

variable [Preorder ℬ]

/-- A monotone function $t : \mathcal{B} \to \mathbb{R}_{\ge 0}^\infty$ is a *decision curve* for
a binary test family $\varphi$ if $\varphi(X, b) = \mathbf{1}\{\Lambda(X) \ge t(b)\}$ $P$-a.s. for
every $b \in \mathcal{B}$. -/
def IsDecisionCurve [MeasurableSpace 𝒳] (P Q : Measure 𝒳) (φ : 𝒳 → ℬ → ℝ)
    (t : ℬ → ℝ≥0∞) : Prop :=
  Monotone t ∧
    ∀ b : ℬ, ∀ᵐ x ∂P, φ x b = if t b ≤ ENNReal.ofReal (likelihoodRatio P Q x) then 1 else 0

/-- Definitional expansion of `IsDecisionCurve`. -/
lemma isDecisionCurve_def [MeasurableSpace 𝒳] (P Q : Measure 𝒳) (φ : 𝒳 → ℬ → ℝ)
    (t : ℬ → ℝ≥0∞) :
    IsDecisionCurve P Q φ t =
      (Monotone t ∧
        ∀ b : ℬ, ∀ᵐ x ∂P,
          φ x b = if t b ≤ ENNReal.ofReal (likelihoodRatio P Q x) then 1 else 0) :=
  (rfl)

/-- Definition 5.12 (Minimal decision curve): whenever $\sup_{b < b^*} L_b(0, 1) = L_{b^*}(0, 1)$,
either $\sup_{b < b^*} t(b) = t(b^*)$ or
$P(\sup_{b < b^*} t(b) \le \Lambda(X) < t(b^*)) = 0$. -/
def HasMinimalDecisionCurve [MeasurableSpace 𝒳] (P Q : Measure 𝒳) (L : LossFamily ℬ)
    (φ : 𝒳 → ℬ → ℝ) (t : ℬ → ℝ≥0∞) : Prop :=
  IsDecisionCurve P Q φ t ∧
    ∀ bStar : ℬ,
      (⨆ (b : ℬ) (_ : b < bStar), ENNReal.ofReal (L.typeI b)) = ENNReal.ofReal (L.typeI bStar) →
      (⨆ (b : ℬ) (_ : b < bStar), t b) = t bStar ∨
        P {x | (⨆ (b : ℬ) (_ : b < bStar), t b) ≤ ENNReal.ofReal (likelihoodRatio P Q x) ∧
          ENNReal.ofReal (likelihoodRatio P Q x) < t bStar} = 0

/-- Definitional expansion of `HasMinimalDecisionCurve`. -/
lemma hasMinimalDecisionCurve_def [MeasurableSpace 𝒳] (P Q : Measure 𝒳) (L : LossFamily ℬ)
    (φ : 𝒳 → ℬ → ℝ) (t : ℬ → ℝ≥0∞) :
    HasMinimalDecisionCurve P Q L φ t =
      (IsDecisionCurve P Q φ t ∧
        ∀ bStar : ℬ,
          (⨆ (b : ℬ) (_ : b < bStar), ENNReal.ofReal (L.typeI b)) =
            ENNReal.ofReal (L.typeI bStar) →
          (⨆ (b : ℬ) (_ : b < bStar), t b) = t bStar ∨
            P {x | (⨆ (b : ℬ) (_ : b < bStar), t b) ≤ ENNReal.ofReal (likelihoodRatio P Q x) ∧
              ENNReal.ofReal (likelihoodRatio P Q x) < t bStar} = 0) :=
  (rfl)

/-- Condition `(C1)`: $\liminf_{b \to \sup(\mathcal{B})} L_b(1, 0) / L_b(0, 1)
= 0$, expressed as: for every $\varepsilon > 0$ and every $b_0 \in \mathcal{B}$, there exists
$b \ge b_0$ with $L_b(1, 0) / L_b(0, 1) < \varepsilon$. -/
def SatisfiesC1 (L : LossFamily ℬ) : Prop :=
  ∀ ε > 0, ∀ b₀ : ℬ, ∃ b : ℬ, b₀ ≤ b ∧ L.typeII b / L.typeI b < ε

/-- Definitional expansion of `SatisfiesC1`. -/
lemma satisfiesC1_def (L : LossFamily ℬ) :
    SatisfiesC1 L = ∀ ε > 0, ∀ b₀ : ℬ, ∃ b : ℬ, b₀ ≤ b ∧ L.typeII b / L.typeI b < ε :=
  (rfl)

/-- Condition `(C2)`: there exists $M > 0$ such that
$\mathcal{L} \subseteq [M, \infty)$ and $\mathcal{L}$ is dense in $[M, \infty)$. -/
def SatisfiesC2 (L : LossFamily ℬ) : Prop :=
  ∃ M > 0, lossSpan L ⊆ Set.Ici M ∧ Set.Ici M ⊆ closure (lossSpan L)

/-- Definitional expansion of `SatisfiesC2`. -/
lemma satisfiesC2_def (L : LossFamily ℬ) :
    SatisfiesC2 L = ∃ M > 0, lossSpan L ⊆ Set.Ici M ∧ Set.Ici M ⊆ closure (lossSpan L) :=
  (rfl)

/-- Condition `(C2)` implies `HasLossGtOne L`. -/
lemma SatisfiesC2.hasLossGtOne {L : LossFamily ℬ} (hC2 : SatisfiesC2 L) : HasLossGtOne L := by
  obtain ⟨M, _, _, hdense⟩ := hC2
  have hmem : max M 2 ∈ closure (lossSpan L) := hdense (le_max_left M 2)
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨y, hy, hdist⟩ := hmem (1 / 2) (by norm_num)
  obtain ⟨b, rfl⟩ := mem_lossSpan_iff.mp hy
  rw [Real.dist_eq, abs_lt] at hdist
  have h2 : (2 : ℝ) ≤ max M 2 := le_max_right M 2
  exact hasLossGtOne_iff.mpr ⟨b, by linarith⟩

/-- Condition `(C2)` implies `supTypeILoss L = ∞`. -/
lemma SatisfiesC2.supTypeILoss_eq_top {L : LossFamily ℬ} (hC2 : SatisfiesC2 L) :
    supTypeILoss L = ∞ := by
  obtain ⟨M, _, _, hdense⟩ := hC2
  refine eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_)
  lift c to ℝ≥0 using hc.ne
  have hmem : max M ((c : ℝ) + 2) ∈ closure (lossSpan L) := hdense (le_max_left M _)
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨y, hy, hdist⟩ := hmem 1 zero_lt_one
  obtain ⟨b, rfl⟩ := mem_lossSpan_iff.mp hy
  rw [Real.dist_eq, abs_lt] at hdist
  have hc2 : (c : ℝ) + 2 ≤ max M ((c : ℝ) + 2) := le_max_right M _
  have hcb : (c : ℝ) < L.typeI b := by linarith
  calc (c : ℝ≥0∞) = ENNReal.ofReal (c : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ < ENNReal.ofReal (L.typeI b) := (ENNReal.ofReal_lt_ofReal_iff (L.typeI_pos b)).mpr hcb
    _ ≤ supTypeILoss L := le_supTypeILoss L b

end DecisionCurvesAndConditions

end Papers.arxiv_2508_00770

end
