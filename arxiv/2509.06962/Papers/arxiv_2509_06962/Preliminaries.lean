module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elvin Rada, "Fixed Point Theorems for Kannan and Chatterjea-type Mappings in Probabilistic Cone
Metric Spaces", arXiv:2509.06962, https://arxiv.org/abs/2509.06962v1.
Original paper copyright (c) 2025 Elvin Rada, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Topology.MetricSpace.ConeMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.ProbabilisticMetricSpace.Defs
public import PaperLib.Topology.MetricSpace.ProbabilisticMetricSpace.Contraction

/-!
# Preliminaries for Probabilistic Cone Metric Spaces (`arXiv:2509.06962`)

This module formalizes Section 2 (`Preliminaries`, Definitions 2.1–2.8) of Elvin Rada,
*"Fixed Point Theorems for Kannan and Chatterjea-type Mappings in Probabilistic Cone Metric
Spaces"* (`arXiv:2509.06962`).

Specifically, it provides the Section 2 interfaces bridging directly to
`ConeMetric` (`PaperLib.Topology.MetricSpace.ConeMetricSpace.Basic`) and
`ProbabilisticMetric` (`PaperLib.Topology.MetricSpace.ProbabilisticMetricSpace.Defs` and
`PaperLib.Topology.MetricSpace.ProbabilisticMetricSpace.Contraction`):

1. **Cones and normal cones (Definition 2.1)**: `ConeMetric.IsCone`, `ConeMetric.IsNormalCone`,
   and `ConeMetric.coneLe`.
2. **Distribution functions (Definition 2.2)**: `ProbabilisticMetric.IsDistFun` and its basic API.
3. **Probabilistic cone metrics (Definition 2.3)**: `IsProbConeMetric` over an arbitrary normed
   real space `E` with normal cone `P ⊆ E` paired with an isometric/order-preserving cone
   embedding `ι : ℝ → E` sending `[0, 1]` into `P` (capturing the real probability values of
   distribution functions inside `P`), together with the canonical `E = ℝ, P = Set.Ici 0, ι = id`
   specialization `IsStdProbConeMetric` and its exact equivalence with
   `ProbabilisticMetric.IsMengerSpace`.
4. **Sequential convergence, Cauchy sequences, completeness, and contractions (Definitions
   2.4–2.8)**: `ProbabilisticMetric.TauConvergesTo`, `ProbabilisticMetric.IsCauchySeq`,
   `ProbabilisticMetric.IsComplete`, `ProbabilisticMetric.IsProbKannanContraction`, and
   `ProbabilisticMetric.IsProbChatterjeaContraction`.

## Main declarations

- `Papers.arxiv_2509_06962.IsProbConeMetric`, `Papers.arxiv_2509_06962.isProbConeMetric_def`,
  `Papers.arxiv_2509_06962.isProbConeMetric_iff`,
  `Papers.arxiv_2509_06962.IsStdProbConeMetric`,
  `Papers.arxiv_2509_06962.isStdProbConeMetric_iff_isMengerSpace`.
- `Papers.arxiv_2509_06962.IsProbConeMetric.isMengerSpace`.

## Source correspondence

- `arXiv:2509.06962` (main compiled TeX source):
  - Section 2, Definition 2.1 (Cone, lines 111–120): `ConeMetric.IsCone`,
    `ConeMetric.IsNormalCone`, `ConeMetric.coneLe`.
  - Section 2, Definition 2.2 (Distribution Function, lines 122–134):
    `ProbabilisticMetric.IsDistFun`.
  - Section 2, Definition 2.3 (Probabilistic Cone Metric, lines 136–152):
    `Papers.arxiv_2509_06962.IsProbConeMetric`, `Papers.arxiv_2509_06962.IsStdProbConeMetric`,
    `Papers.arxiv_2509_06962.isStdProbConeMetric_iff_isMengerSpace`.
  - Section 2, Definitions 2.4–2.6 ($\tau$-Convergence, Cauchy Sequence, Completeness, lines
    154–164): `ProbabilisticMetric.TauConvergesTo`, `ProbabilisticMetric.IsCauchySeq`,
    `ProbabilisticMetric.IsComplete`.
  - Section 2, Definitions 2.7–2.8 (Kannan-Type and Chatterjea-Type Contractions, lines 166–178):
    `ProbabilisticMetric.IsProbKannanContraction`,
    `ProbabilisticMetric.IsProbChatterjeaContraction`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for Definition 2.3(4)
(evaluating $F_{x, y}(t) \in P$ where $F_{x, y} : \mathbb{R} \to [0, 1]$ takes real values while
$P \subseteq E$ lives in an arbitrary Banach space).
-/

public section

namespace Papers.arxiv_2509_06962

open PaperLib.ConeMetric PaperLib.ProbabilisticMetric

section Definitions

/-- Definition 2.3 of `arXiv:2509.06962` for an arbitrary Banach cone `(E, P)` equipped with a
non-trivial `ℝ`-linear probability-range embedding `ι : ℝ → E`: `(X, F, T)` is a *probabilistic cone
metric space* over `(E, P, ι)` if `(X, F, T)` satisfies the Menger space axioms with continuous
`t`-norm `T`, `(E, P)` is a normal cone in a real normed space, `ι` is `ℝ`-linear with `ι 1 ≠ 0`
(hence injective; whenever `X` is nonempty, `ι 1 = ι (F x x 1) ∈ P` so `ι` maps `[0, ∞)` into
`P`), and `ι (F x y t) ∈ P` for all `x, y : X` and `t > 0`.

For the standard scalar cone `E = ℝ`, `P = Set.Ici 0`, and `ι = id`, this reduces directly to
`ProbabilisticMetric.IsMengerSpace F T ∧ IsContinuousTNorm T`. -/
@[expose, nolint defsWithUnderscore]
def IsProbConeMetric {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Set E) (ι : ℝ → E) (F : X → X → ℝ → ℝ) (T : ℝ → ℝ → ℝ) : Prop :=
  IsCone P ∧ IsNormalCone P ∧ IsLinearMap ℝ ι ∧ ι 1 ≠ 0 ∧ IsContinuousTNorm T ∧
    IsMengerSpace F T ∧ ∀ x y : X, ∀ t : ℝ, 0 < t → ι (F x y t) ∈ P

lemma isProbConeMetric_def {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Set E) (ι : ℝ → E) (F : X → X → ℝ → ℝ) (T : ℝ → ℝ → ℝ) :
    IsProbConeMetric P ι F T =
      (IsCone P ∧ IsNormalCone P ∧ IsLinearMap ℝ ι ∧ ι 1 ≠ 0 ∧ IsContinuousTNorm T ∧
        IsMengerSpace F T ∧ ∀ x y : X, ∀ t : ℝ, 0 < t → ι (F x y t) ∈ P) := rfl

@[simp, grind =]
lemma isProbConeMetric_iff {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {ι : ℝ → E} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ} :
    IsProbConeMetric P ι F T ↔
      IsCone P ∧ IsNormalCone P ∧ IsLinearMap ℝ ι ∧ ι 1 ≠ 0 ∧ IsContinuousTNorm T ∧
        IsMengerSpace F T ∧ ∀ x y : X, ∀ t : ℝ, 0 < t → ι (F x y t) ∈ P := Iff.rfl

lemma IsProbConeMetric.isCone {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {ι : ℝ → E} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (h : IsProbConeMetric P ι F T) : IsCone P := h.1

lemma IsProbConeMetric.isNormalCone {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {ι : ℝ → E} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (h : IsProbConeMetric P ι F T) : IsNormalCone P := h.2.1

lemma IsProbConeMetric.isLinearMap {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {ι : ℝ → E} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (h : IsProbConeMetric P ι F T) : IsLinearMap ℝ ι := h.2.2.1

lemma IsProbConeMetric.map_one_ne_zero {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {ι : ℝ → E} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (h : IsProbConeMetric P ι F T) : ι 1 ≠ 0 := h.2.2.2.1

lemma IsProbConeMetric.isContinuousTNorm {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {ι : ℝ → E} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (h : IsProbConeMetric P ι F T) : IsContinuousTNorm T := h.2.2.2.2.1

lemma IsProbConeMetric.isMengerSpace {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {ι : ℝ → E} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (h : IsProbConeMetric P ι F T) : IsMengerSpace F T := h.2.2.2.2.2.1

lemma IsProbConeMetric.mem_cone {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {ι : ℝ → E} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (h : IsProbConeMetric P ι F T) (x y : X) {t : ℝ} (ht : 0 < t) : ι (F x y t) ∈ P :=
  h.2.2.2.2.2.2 x y t ht

/-- Standard real-cone specialization of Definition 2.3 (`E = ℝ`, `P = Set.Ici 0`, `ι = id`). -/
@[expose, nolint defsWithUnderscore]
def IsStdProbConeMetric {X : Type*} (F : X → X → ℝ → ℝ) (T : ℝ → ℝ → ℝ) : Prop :=
  IsProbConeMetric (Set.Ici (0 : ℝ)) id F T

lemma isStdProbConeMetric_def {X : Type*} (F : X → X → ℝ → ℝ) (T : ℝ → ℝ → ℝ) :
    IsStdProbConeMetric F T = IsProbConeMetric (Set.Ici (0 : ℝ)) id F T := rfl

/-- In the standard real-cone specialization `(E = ℝ, P = [0, ∞), ι = id)`, Definition 2.3 is
equivalent to being a Menger probabilistic metric space with continuous $t$-norm $T$. -/
@[simp, grind =]
theorem isStdProbConeMetric_iff_isMengerSpace {X : Type*} {F : X → X → ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} :
    IsStdProbConeMetric F T ↔ IsContinuousTNorm T ∧ IsMengerSpace F T := by
  rw [isStdProbConeMetric_def, isProbConeMetric_iff]
  constructor
  · rintro ⟨_, _, _, _, hTc, hM, _⟩
    exact ⟨hTc, hM⟩
  · rintro ⟨hTc, hM⟩
    have hlin : IsLinearMap ℝ (id : ℝ → ℝ) := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    refine ⟨isCone_Ici, isNormalCone_Ici, hlin, one_ne_zero, hTc, hM, fun x y t _ ↦ ?_⟩
    exact Set.mem_Ici.mpr ((hM.isDistFun x y).nonneg t)

end Definitions

end Papers.arxiv_2509_06962
