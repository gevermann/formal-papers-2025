module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioan Trifoi, "Fixed points theorems for
   $b$-enriched multivalued nonexpansive mappings and *-$b$-enriched nonexpansive mappings",
   arXiv:2503.23309, https://arxiv.org/abs/2503.23309. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23309.PreliminariesCore

/-!
# Preliminaries for $b$-Enriched Multivalued and \*-$b$-Enriched Nonexpansive Mappings

This module formalizes the $b$-enriched nonexpansive definitions, fixed-point invariance under
averaging, Goebel--Lim fixed-point existence, and closedness/convexity of the fixed-point set
from Section 1 of Ioan Trifoi, *"Fixed points theorems for $b$-enriched multivalued nonexpansive
mappings and \*-\(b\)-enriched nonexpansive mappings"* (`arXiv:2503.23309`), in Lean with
standard axioms. It also re-exports `PreliminariesCore`.

## Main declarations

- `IsEnrichedNonexpansiveWithOn`, `IsEnrichedNonexpansiveWith`, `IsEnrichedNonexpansiveOn`,
  `IsEnrichedNonexpansive`, `IsMultivaluedNonexpansiveOn`,
  `IsEnrichedMultivaluedNonexpansiveWithOn`, `IsEnrichedMultivaluedNonexpansiveWith`,
  `IsEnrichedMultivaluedNonexpansiveOn`, `IsEnrichedMultivaluedNonexpansive`,
  `isEnrichedMultivaluedNonexpansiveWithOn_iff_averagedSetMap`: $b$-enriched nonexpansive
  single-valued and multivalued mappings and their reduction to $T_{1/(b+1)}$.
- `multivaluedFixedPtsOn_averagedSetMap`, `exists_counterexample_fpTTl_zero`: fixed-point
  invariance under nonzero averaging and counterexample at $\mu = 0$.
- `exists_strictMono_asymptoticRadiusOn_subseq_eq`, `exists_fixedPt_of_isMultivaluedNonexpansiveOn`,
  `exists_fixedPt_of_isEnrichedMultivaluedNonexpansiveOn`: Goebel--Lim asymptotic-center proof of
  fixed-point existence for compact-valued $b$-enriched multivalued nonexpansive mappings in
  uniformly convex Banach spaces.
- `isClosed_and_convex_fixedPts_of_isEnrichedMultivaluedNonexpansiveOn`,
  `isClosed_and_convex_fixedPts_hilbert`: closedness and convexity of the fixed-point set under
  the endpoint condition.

## Source correspondence

- `\label{b-enriched nonexpansive mapping}`: `IsEnrichedNonexpansiveWithOn`,
  `IsEnrichedNonexpansiveWith`, `IsEnrichedNonexpansiveOn`, `IsEnrichedNonexpansive`,
  `isEnrichedNonexpansiveWithOn_zero_iff`
- `\label{benrichedmultivaluednonexpansive}`: `IsEnrichedMultivaluedNonexpansiveWithOn`,
  `IsEnrichedMultivaluedNonexpansiveWith`, `IsEnrichedMultivaluedNonexpansiveOn`,
  `IsEnrichedMultivaluedNonexpansive`, `isEnrichedMultivaluedNonexpansiveWithOn_zero_iff`,
  `isEnrichedMultivaluedNonexpansiveWithOn_iff_averagedSetMap`
- `\label{Abbasexistence}`: `exists_fixedPt_of_isEnrichedMultivaluedNonexpansiveOn`
- `\label{fpclosedconvex}`: `isClosed_and_convex_fixedPts_of_isEnrichedMultivaluedNonexpansiveOn`,
  `isClosed_and_convex_fixedPts_hilbert`
- `\label{fpTTl}`: `multivaluedFixedPtsOn_averagedSetMap`, `exists_counterexample_fpTTl_zero`

## Formalization Notes

In `\label{fpTTl}`, the identity $F(T_\lambda) = F(T)$ requires $\lambda \ne 0$; at $\lambda = 0$
the averaged map degenerates to $x \mapsto \{x\}$ when values are nonempty, which need not have
the same fixed points as $T$ (witnessed by `exists_counterexample_fpTTl_zero`).
-/

@[expose] public section

open Bornology Filter Set
open scoped NNReal Pointwise Topology

namespace Papers.arxiv_2503_23309

/-! ### $b$-Enriched Nonexpansive and Multivalued Nonexpansive Mappings -/

section EnrichedDefinitions

section SingleValued

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A single-valued mapping `T : E → E` is $b$-enriched nonexpansive on `C ⊆ E` if $b \ge 0$ and
$\|b(x - y) + (T(x) - T(y))\| \le (b + 1)\|x - y\|$ for all $x, y \in C$. -/
def IsEnrichedNonexpansiveWithOn (b : ℝ) (C : Set E) (T : E → E) : Prop :=
  0 ≤ b ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ‖b • (x - y) + (T x - T y)‖ ≤ (b + 1) * ‖x - y‖

/-- Definitional equality for `IsEnrichedNonexpansiveWithOn`. -/
theorem isEnrichedNonexpansiveWithOn_def (b : ℝ) (C : Set E) (T : E → E) :
    IsEnrichedNonexpansiveWithOn b C T =
      (0 ≤ b ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C →
        ‖b • (x - y) + (T x - T y)‖ ≤ (b + 1) * ‖x - y‖) := rfl

/-- Characterization of `IsEnrichedNonexpansiveWithOn`. -/
@[simp, grind =]
theorem isEnrichedNonexpansiveWithOn_iff {b : ℝ} {C : Set E} {T : E → E} :
    IsEnrichedNonexpansiveWithOn b C T ↔
      0 ≤ b ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C →
        ‖b • (x - y) + (T x - T y)‖ ≤ (b + 1) * ‖x - y‖ := Iff.rfl

/-- A single-valued mapping `T : E → E` is globally $b$-enriched nonexpansive if $b \ge 0$ and
$\|b(x - y) + (T(x) - T(y))\| \le (b + 1)\|x - y\|$ for all $x, y \in E$. -/
def IsEnrichedNonexpansiveWith (b : ℝ) (T : E → E) : Prop :=
  0 ≤ b ∧ ∀ x y : E, ‖b • (x - y) + (T x - T y)‖ ≤ (b + 1) * ‖x - y‖

/-- Definitional equality for `IsEnrichedNonexpansiveWith`. -/
theorem isEnrichedNonexpansiveWith_def (b : ℝ) (T : E → E) :
    IsEnrichedNonexpansiveWith b T =
      (0 ≤ b ∧ ∀ x y : E, ‖b • (x - y) + (T x - T y)‖ ≤ (b + 1) * ‖x - y‖) := rfl

/-- Characterization of `IsEnrichedNonexpansiveWith`. -/
@[simp, grind =]
theorem isEnrichedNonexpansiveWith_iff {b : ℝ} {T : E → E} :
    IsEnrichedNonexpansiveWith b T ↔
      0 ≤ b ∧ ∀ x y : E, ‖b • (x - y) + (T x - T y)‖ ≤ (b + 1) * ‖x - y‖ := Iff.rfl

/-- On `Set.univ`, `IsEnrichedNonexpansiveWithOn` coincides with `IsEnrichedNonexpansiveWith`. -/
theorem isEnrichedNonexpansiveWithOn_univ {b : ℝ} {T : E → E} :
    IsEnrichedNonexpansiveWithOn b Set.univ T ↔ IsEnrichedNonexpansiveWith b T := by
  simp [isEnrichedNonexpansiveWithOn_iff, isEnrichedNonexpansiveWith_iff]

/-- A mapping `T : E → E` is enriched nonexpansive on `C` if it is $b$-enriched nonexpansive on `C`
for some $b \ge 0$. -/
def IsEnrichedNonexpansiveOn (C : Set E) (T : E → E) : Prop :=
  ∃ b, IsEnrichedNonexpansiveWithOn b C T

/-- Definitional equality for `IsEnrichedNonexpansiveOn`. -/
theorem isEnrichedNonexpansiveOn_def (C : Set E) (T : E → E) :
    IsEnrichedNonexpansiveOn C T = (∃ b, IsEnrichedNonexpansiveWithOn b C T) := rfl

/-- Characterization of `IsEnrichedNonexpansiveOn`. -/
@[simp, grind =]
theorem isEnrichedNonexpansiveOn_iff {C : Set E} {T : E → E} :
    IsEnrichedNonexpansiveOn C T ↔ ∃ b, IsEnrichedNonexpansiveWithOn b C T := Iff.rfl

/-- A mapping `T : E → E` is globally enriched nonexpansive if it is $b$-enriched nonexpansive for
some $b \ge 0$. -/
def IsEnrichedNonexpansive (T : E → E) : Prop :=
  ∃ b, IsEnrichedNonexpansiveWith b T

/-- Definitional equality for `IsEnrichedNonexpansive`. -/
theorem isEnrichedNonexpansive_def (T : E → E) :
    IsEnrichedNonexpansive T = (∃ b, IsEnrichedNonexpansiveWith b T) := rfl

/-- Characterization of `IsEnrichedNonexpansive`. -/
@[simp, grind =]
theorem isEnrichedNonexpansive_iff {T : E → E} :
    IsEnrichedNonexpansive T ↔ ∃ b, IsEnrichedNonexpansiveWith b T := Iff.rfl

/-- Globally $0$-enriched nonexpansiveness is equivalent to $1$-Lipschitz continuity. -/
theorem isEnrichedNonexpansiveWith_zero_iff_lipschitzWith {T : E → E} :
    IsEnrichedNonexpansiveWith 0 T ↔ LipschitzWith 1 T := by
  simp [isEnrichedNonexpansiveWith_iff, lipschitzWith_iff_dist_le_mul, dist_eq_norm]

end SingleValued

section SingleValuedNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A mapping is $0$-enriched nonexpansive on `C` if and only if it is nonexpansive on `C`. -/
theorem isEnrichedNonexpansiveWithOn_zero_iff {C : Set E} {T : E → E} :
    IsEnrichedNonexpansiveWithOn 0 C T ↔ IsNonexpansiveOn C T := by
  simp [isEnrichedNonexpansiveWithOn_iff, isNonexpansiveOn_iff]

/-- For $b \ge 0$, `T` is $b$-enriched nonexpansive on `C` if and only if its Krasnoselskii average
`krasnoselskiiAvg (1 / (b + 1)) T` is nonexpansive on `C`. -/
theorem isEnrichedNonexpansiveWithOn_iff_isNonexpansiveOn_krasnoselskiiAvg {b : ℝ} (hb : 0 ≤ b)
    {C : Set E} {T : E → E} :
    IsEnrichedNonexpansiveWithOn b C T ↔
      IsNonexpansiveOn C (krasnoselskiiAvg (1 / (b + 1)) T) := by
  have hb1 : 0 < b + 1 := by linarith
  have h1 : 1 - (b + 1)⁻¹ = (b + 1)⁻¹ * b := by field_simp; ring
  rw [isEnrichedNonexpansiveWithOn_iff, isNonexpansiveOn_iff]
  refine ⟨fun ⟨_, h⟩ x hx y hy ↦ ?_, fun h ↦ ⟨hb, fun x hx y hy ↦ ?_⟩⟩
  · rw [krasnoselskiiAvg_sub_krasnoselskiiAvg, one_div, h1, ← smul_smul, ← smul_add,
      norm_smul_of_nonneg (inv_nonneg.mpr hb1.le), inv_mul_le_iff₀ hb1]
    exact h hx hy
  · have h' := h hx hy
    rw [krasnoselskiiAvg_sub_krasnoselskiiAvg, one_div, h1, ← smul_smul, ← smul_add,
      norm_smul_of_nonneg (inv_nonneg.mpr hb1.le), inv_mul_le_iff₀ hb1] at h'
    exact h'

end SingleValuedNormed

section Multivalued

section MultivaluedDef

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A multivalued mapping `T : E → Set E` is Hausdorff nonexpansive on `C` if
$H(T(x), T(y)) \le \|x - y\|$ for all $x, y \in C$. -/
def IsMultivaluedNonexpansiveOn (C : Set E) (T : E → Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → Metric.hausdorffDist (T x) (T y) ≤ ‖x - y‖

/-- Definitional equality for `IsMultivaluedNonexpansiveOn`. -/
theorem isMultivaluedNonexpansiveOn_def (C : Set E) (T : E → Set E) :
    IsMultivaluedNonexpansiveOn C T =
      (∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → Metric.hausdorffDist (T x) (T y) ≤ ‖x - y‖) := rfl

/-- Characterization of `IsMultivaluedNonexpansiveOn`. -/
@[simp, grind =]
theorem isMultivaluedNonexpansiveOn_iff {C : Set E} {T : E → Set E} :
    IsMultivaluedNonexpansiveOn C T ↔
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → Metric.hausdorffDist (T x) (T y) ≤ ‖x - y‖ := Iff.rfl

end MultivaluedDef

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A multivalued mapping `T : E → Set E` is $b$-enriched multivalued nonexpansive on `C ⊆ E` if
$b \ge 0$ and $H(bx + T(x), by + T(y)) \le (b + 1)\|x - y\|$ for all $x, y \in C$. -/
def IsEnrichedMultivaluedNonexpansiveWithOn (b : ℝ) (C : Set E) (T : E → Set E) : Prop :=
  0 ≤ b ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C →
    Metric.hausdorffDist ((fun u ↦ b • x + u) '' T x) ((fun v ↦ b • y + v) '' T y) ≤
      (b + 1) * ‖x - y‖

/-- Definitional equality for `IsEnrichedMultivaluedNonexpansiveWithOn`. -/
theorem isEnrichedMultivaluedNonexpansiveWithOn_def (b : ℝ) (C : Set E) (T : E → Set E) :
    IsEnrichedMultivaluedNonexpansiveWithOn b C T =
      (0 ≤ b ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C →
        Metric.hausdorffDist ((fun u ↦ b • x + u) '' T x) ((fun v ↦ b • y + v) '' T y) ≤
          (b + 1) * ‖x - y‖) := rfl

/-- Characterization of `IsEnrichedMultivaluedNonexpansiveWithOn`. -/
@[simp, grind =]
theorem isEnrichedMultivaluedNonexpansiveWithOn_iff {b : ℝ} {C : Set E} {T : E → Set E} :
    IsEnrichedMultivaluedNonexpansiveWithOn b C T ↔
      0 ≤ b ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C →
        Metric.hausdorffDist ((fun u ↦ b • x + u) '' T x) ((fun v ↦ b • y + v) '' T y) ≤
          (b + 1) * ‖x - y‖ := Iff.rfl

/-- A $b$-enriched multivalued nonexpansive mapping has $b \ge 0$. -/
theorem IsEnrichedMultivaluedNonexpansiveWithOn.nonneg {b : ℝ} {C : Set E} {T : E → Set E}
    (hT : IsEnrichedMultivaluedNonexpansiveWithOn b C T) : 0 ≤ b := hT.1

/-- Hausdorff inequality for a $b$-enriched multivalued nonexpansive mapping on `C`. -/
theorem IsEnrichedMultivaluedNonexpansiveWithOn.hausdorffDist_le {b : ℝ} {C : Set E}
    {T : E → Set E} (hT : IsEnrichedMultivaluedNonexpansiveWithOn b C T) {x y : E}
    (hx : x ∈ C) (hy : y ∈ C) :
    Metric.hausdorffDist ((fun u ↦ b • x + u) '' T x) ((fun v ↦ b • y + v) '' T y) ≤
      (b + 1) * ‖x - y‖ :=
  hT.2 hx hy

/-- A multivalued mapping `T : E → Set E` is globally $b$-enriched multivalued nonexpansive if it
is closed-bounded valued and satisfies `IsEnrichedMultivaluedNonexpansiveWithOn b Set.univ T`. -/
def IsEnrichedMultivaluedNonexpansiveWith (b : ℝ) (T : E → Set E) : Prop :=
  Metric.IsClosedBoundedValued T ∧ IsEnrichedMultivaluedNonexpansiveWithOn b Set.univ T

/-- Definitional equality for `IsEnrichedMultivaluedNonexpansiveWith`. -/
theorem isEnrichedMultivaluedNonexpansiveWith_def (b : ℝ) (T : E → Set E) :
    IsEnrichedMultivaluedNonexpansiveWith b T =
      (Metric.IsClosedBoundedValued T ∧ IsEnrichedMultivaluedNonexpansiveWithOn b Set.univ T) :=
  rfl

/-- Characterization of `IsEnrichedMultivaluedNonexpansiveWith`. -/
@[simp, grind =]
theorem isEnrichedMultivaluedNonexpansiveWith_iff {b : ℝ} {T : E → Set E} :
    IsEnrichedMultivaluedNonexpansiveWith b T ↔
      Metric.IsClosedBoundedValued T ∧ IsEnrichedMultivaluedNonexpansiveWithOn b Set.univ T :=
  Iff.rfl

/-- A multivalued mapping `T : E → Set E` is enriched multivalued nonexpansive on `C` if it is
$b$-enriched multivalued nonexpansive on `C` for some $b \ge 0$. -/
def IsEnrichedMultivaluedNonexpansiveOn (C : Set E) (T : E → Set E) : Prop :=
  ∃ b, IsEnrichedMultivaluedNonexpansiveWithOn b C T

/-- Definitional equality for `IsEnrichedMultivaluedNonexpansiveOn`. -/
theorem isEnrichedMultivaluedNonexpansiveOn_def (C : Set E) (T : E → Set E) :
    IsEnrichedMultivaluedNonexpansiveOn C T =
      (∃ b, IsEnrichedMultivaluedNonexpansiveWithOn b C T) := rfl

/-- Characterization of `IsEnrichedMultivaluedNonexpansiveOn`. -/
@[simp, grind =]
theorem isEnrichedMultivaluedNonexpansiveOn_iff {C : Set E} {T : E → Set E} :
    IsEnrichedMultivaluedNonexpansiveOn C T ↔
      ∃ b, IsEnrichedMultivaluedNonexpansiveWithOn b C T := Iff.rfl

/-- A multivalued mapping `T : E → Set E` is globally enriched multivalued nonexpansive if it is
$b$-enriched multivalued nonexpansive for some $b \ge 0$. -/
def IsEnrichedMultivaluedNonexpansive (T : E → Set E) : Prop :=
  ∃ b, IsEnrichedMultivaluedNonexpansiveWith b T

/-- Definitional equality for `IsEnrichedMultivaluedNonexpansive`. -/
theorem isEnrichedMultivaluedNonexpansive_def (T : E → Set E) :
    IsEnrichedMultivaluedNonexpansive T =
      (∃ b, IsEnrichedMultivaluedNonexpansiveWith b T) := rfl

/-- Characterization of `IsEnrichedMultivaluedNonexpansive`. -/
@[simp, grind =]
theorem isEnrichedMultivaluedNonexpansive_iff {T : E → Set E} :
    IsEnrichedMultivaluedNonexpansive T ↔
      ∃ b, IsEnrichedMultivaluedNonexpansiveWith b T := Iff.rfl

/-- A multivalued mapping is $0$-enriched multivalued nonexpansive on `C` if and only if it is
Hausdorff nonexpansive on `C`. -/
theorem isEnrichedMultivaluedNonexpansiveWithOn_zero_iff {C : Set E} {T : E → Set E} :
    IsEnrichedMultivaluedNonexpansiveWithOn 0 C T ↔ IsMultivaluedNonexpansiveOn C T := by
  simp [isEnrichedMultivaluedNonexpansiveWithOn_iff, isMultivaluedNonexpansiveOn_iff]

/-- Equivalence between $b$-enriched multivalued nonexpansiveness of `T` on `C` (for $b \ge 0$) and
Hausdorff nonexpansiveness of the averaged mapping `averagedSetMap (1 / (b + 1)) T` on `C`. -/
theorem isEnrichedMultivaluedNonexpansiveWithOn_iff_averagedSetMap {b : ℝ} (hb : 0 ≤ b)
    {C : Set E} {T : E → Set E} :
    IsEnrichedMultivaluedNonexpansiveWithOn b C T ↔
      IsMultivaluedNonexpansiveOn C (averagedSetMap (1 / (b + 1)) T) := by
  have hb1 : 0 < b + 1 := by linarith
  rw [isEnrichedMultivaluedNonexpansiveWithOn_iff, isMultivaluedNonexpansiveOn_iff]
  refine ⟨fun ⟨_, h⟩ x hx y hy ↦ ?_, fun h ↦ ⟨hb, fun x hx y hy ↦ ?_⟩⟩
  · have hxy := h hx hy
    rw [hausdorffDist_add_eq_mul_averagedSetMap hb T x y] at hxy
    exact (mul_le_mul_iff_right₀ hb1).mp hxy
  · rw [hausdorffDist_add_eq_mul_averagedSetMap hb T x y]
    exact mul_le_mul_of_nonneg_left (h hx hy) hb1.le

/-- Any $b$-enriched multivalued nonexpansive mapping on `C` has Hausdorff nonexpansive averaged
mapping `averagedSetMap (1 / (b + 1)) T` on `C`. -/
theorem IsEnrichedMultivaluedNonexpansiveWithOn.isMultivaluedNonexpansiveOn_averagedSetMap
    {b : ℝ} {C : Set E} {T : E → Set E} (hT : IsEnrichedMultivaluedNonexpansiveWithOn b C T) :
    IsMultivaluedNonexpansiveOn C (averagedSetMap (1 / (b + 1)) T) :=
  (isEnrichedMultivaluedNonexpansiveWithOn_iff_averagedSetMap hT.nonneg).mp hT

/-- `IsEnrichedMultivaluedNonexpansiveWithOn b C T` ($b \ge 0$) holds if and only if
`averagedSetMap (1 / (b + 1)) T` is $0$-enriched multivalued nonexpansive on `C`. -/
theorem isEnrichedMultivaluedNonexpansiveWithOn_iff_zero_averagedSetMap {b : ℝ} (hb : 0 ≤ b)
    {C : Set E} {T : E → Set E} :
    IsEnrichedMultivaluedNonexpansiveWithOn b C T ↔
      IsEnrichedMultivaluedNonexpansiveWithOn 0 C (averagedSetMap (1 / (b + 1)) T) :=
  (isEnrichedMultivaluedNonexpansiveWithOn_iff_averagedSetMap hb).trans
    isEnrichedMultivaluedNonexpansiveWithOn_zero_iff.symm

end Multivalued

end EnrichedDefinitions

/-! ### Fixed Points of Averaged Set Maps and Boundary Counterexample -/

section AveragedFixedPoints

/-- For any $\mu \ne 0$, a point $x$ lies in `averagedSetMap μ T x` if and only if $x \in T(x)$. -/
theorem mem_averagedSetMap_self_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {μ : ℝ} (hμ : μ ≠ 0) (T : E → Set E) (x : E) :
    x ∈ averagedSetMap μ T x ↔ x ∈ T x := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hsmul : μ • (y - x) = 0 := by
      calc μ • (y - x) = ((1 - μ) • x + μ • y) - x := by module
        _ = 0 := sub_eq_zero.mpr hyx
    rcases smul_eq_zero.mp hsmul with h0 | hy0
    · exact absurd h0 hμ
    · have hxy : y = x := sub_eq_zero.mp hy0
      rwa [hxy] at hy
  · intro hx
    exact ⟨x, hx, by module⟩

/-- For any real vector space `E`, subset `M : Set E`, multivalued map `T : E → Set E`, and
$\mu \ne 0$, the fixed-point set of `averagedSetMap μ T` on `M` equals that of `T`. -/
theorem multivaluedFixedPtsOn_averagedSetMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    {μ : ℝ} (hμ : μ ≠ 0) (M : Set E) (T : E → Set E) :
    multivaluedFixedPtsOn M (averagedSetMap μ T) = multivaluedFixedPtsOn M T := by
  ext x
  simp only [mem_multivaluedFixedPtsOn_iff, mem_averagedSetMap_self_iff hμ]

/-- Counterexample showing that the fixed-point invariance `F(T_\mu) = F(T)` fails at $\mu = 0$:
on $M = [0, 1] \subseteq \mathbb{R}$ and $T(x) = \{0\}$, `T` is closed-bounded valued on the
convex set `M`, yet `1 ∈ F(T_0)` while `1 ∉ F(T)`. -/
theorem exists_counterexample_fpTTl_zero :
    ∃ (M : Set ℝ) (T : ℝ → Set ℝ), M.Nonempty ∧ Convex ℝ M ∧ IsClosedBoundedValuedOn M T ∧
      multivaluedFixedPtsOn M (averagedSetMap 0 T) ≠ multivaluedFixedPtsOn M T := by
  refine ⟨Set.Icc 0 1, fun _ ↦ {(0 : ℝ)}, ⟨0, by norm_num⟩, convex_Icc 0 1, fun x _ ↦ ?_, ?_⟩
  · exact ⟨fun z hz ↦ by simp only [Set.mem_singleton_iff] at hz; subst hz; norm_num,
      Metric.isClosedBounded_singleton 0⟩
  · intro heq
    have h1_lhs : (1 : ℝ) ∈ multivaluedFixedPtsOn (Set.Icc 0 1)
        (averagedSetMap 0 (fun _ ↦ {(0 : ℝ)})) := by
      refine ⟨by norm_num, ⟨0, rfl, by norm_num⟩⟩
    rw [heq, mem_multivaluedFixedPtsOn_iff] at h1_lhs
    norm_num at h1_lhs

end AveragedFixedPoints

/-! ### Existence of Fixed Points via Goebel--Lim and Nadler -/

section FixedPointExistence

section AsymptoticHelpers

variable {E : Type*} [NormedAddCommGroup E]

private lemma asymptoticRadiusFun_le' {x : ℕ → E} {y : E} {R : ℝ} (hR₀ : 0 ≤ R)
    (hR : ∃ N : ℕ, ∀ n ≥ N, ‖x n - y‖ ≤ R) : asymptoticRadiusFun x y ≤ R := by
  rw [asymptoticRadiusFun_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hR₀, hR⟩

private lemma exists_forall_norm_sub_le_add' {x : ℕ → E} (hx : IsBounded (range x)) (y : E)
    {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ‖x n - y‖ ≤ asymptoticRadiusFun x y + ε := by
  have hne : (eventualNormBounds x y).Nonempty := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hx
    exact ⟨max M 0 + ‖y‖, add_nonneg (le_max_right M 0) (norm_nonneg y), 0, fun n _ ↦
      (norm_sub_le (x n) y).trans
        (add_le_add ((hM (x n) (mem_range_self n)).trans (le_max_left M 0)) le_rfl)⟩
  have hlt : sInf (eventualNormBounds x y) < asymptoticRadiusFun x y + ε := by
    rw [← asymptoticRadiusFun_def]; linarith
  have hbb : BddBelow (eventualNormBounds x y) :=
    ⟨0, fun _ h ↦ (mem_eventualNormBounds_iff.mp h).1⟩
  obtain ⟨R, hR, hRlt⟩ := (csInf_lt_iff hbb hne).mp hlt
  obtain ⟨_, N, hN⟩ := mem_eventualNormBounds_iff.mp hR
  exact ⟨N, fun n hn ↦ (hN n hn).trans hRlt.le⟩

private lemma asymptoticRadiusOn_le' {D : Set E} {x : ℕ → E} (hx : IsBounded (range x))
    {y : E} (hy : y ∈ D) : asymptoticRadiusOn D x ≤ asymptoticRadiusFun x y := by
  rw [asymptoticRadiusOn_def]
  exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact asymptoticRadiusFun_nonneg hx w⟩ ⟨y, hy, rfl⟩

private lemma asymptoticRadiusFun_shift_add (x : ℕ → E) (k : ℕ) (y : E) :
    asymptoticRadiusFun (fun j ↦ x (k + j)) y = asymptoticRadiusFun x y := by
  rw [asymptoticRadiusFun_def, asymptoticRadiusFun_def]
  congr 1
  ext R
  simp only [mem_eventualNormBounds_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨M, hM⟩ ↦ ⟨k + M, fun n hn ↦ ?_⟩,
      fun ⟨N, hN⟩ ↦ ⟨N, fun j hj ↦ hN (k + j) (by omega)⟩⟩
  have hkm := hM (n - k) (by omega)
  rwa [show k + (n - k) = n by omega] at hkm

private lemma asymptoticRadiusOn_shift_add (D : Set E) (x : ℕ → E) (k : ℕ) :
    asymptoticRadiusOn D (fun j ↦ x (k + j)) = asymptoticRadiusOn D x := by
  rw [asymptoticRadiusOn_def, asymptoticRadiusOn_def]
  congr 1
  ext r
  simp only [Set.mem_image, asymptoticRadiusFun_shift_add]

private lemma asymptoticRadiusFun_comp_le {x : ℕ → E} (hx : IsBounded (range x))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (y : E) :
    asymptoticRadiusFun (x ∘ φ) y ≤ asymptoticRadiusFun x y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_forall_norm_sub_le_add' hx y hε
  refine asymptoticRadiusFun_le' (by linarith [asymptoticRadiusFun_nonneg hx y]) ⟨N, fun n hn ↦ ?_⟩
  exact hN (φ n) (hn.trans (hφ.id_le n))

private lemma asymptoticRadiusOn_comp_le {D : Set E} (hDne : D.Nonempty) {x : ℕ → E}
    (hx : IsBounded (range x)) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    asymptoticRadiusOn D (x ∘ φ) ≤ asymptoticRadiusOn D x := by
  have hxφ : IsBounded (range (x ∘ φ)) := hx.subset (range_comp_subset_range φ x)
  rw [asymptoticRadiusOn_def]
  refine le_csInf (hDne.image _) ?_
  rintro _ ⟨y, hyD, rfl⟩
  exact (asymptoticRadiusOn_le' hxφ hyD).trans (asymptoticRadiusFun_comp_le hx hφ y)

/-- Goebel's subsequence regularity lemma: every bounded sequence `u₀ : ℕ → E` admits a strictly
monotone subsequence `w = u₀ ∘ δ` that is `D`-asymptotically regular in the sense that
`asymptoticRadiusOn D (w ∘ σ) = asymptoticRadiusOn D w` for every strictly monotone `σ : ℕ → ℕ`. -/
theorem exists_strictMono_asymptoticRadiusOn_subseq_eq {D : Set E} (hDne : D.Nonempty)
    {u₀ : ℕ → E} (hu₀ : IsBounded (range u₀)) :
    ∃ δ : ℕ → ℕ, StrictMono δ ∧
      ∀ σ : ℕ → ℕ, StrictMono σ →
        asymptoticRadiusOn D ((u₀ ∘ δ) ∘ σ) = asymptoticRadiusOn D (u₀ ∘ δ) := by
  classical
  let radSet : (ℕ → E) → Set ℝ := fun x ↦
    {r : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧ r = asymptoticRadiusOn D (x ∘ φ)}
  have hrad_ne : ∀ x : ℕ → E, (radSet x).Nonempty := fun x ↦
    ⟨asymptoticRadiusOn D x, id, strictMono_id, rfl⟩
  have hrad_bdd : ∀ x : ℕ → E, IsBounded (range x) → BddBelow (radSet x) := fun x hx ↦ by
    refine ⟨0, ?_⟩
    rintro _ ⟨φ, _, rfl⟩
    rw [asymptoticRadiusOn_def]
    refine le_csInf (hDne.image _) ?_
    rintro _ ⟨y, _, rfl⟩
    exact asymptoticRadiusFun_nonneg (hx.subset (range_comp_subset_range φ x)) y
  have hstep : ∀ (k : ℕ) (x : ℕ → E), IsBounded (range x) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        asymptoticRadiusOn D (x ∘ φ) ≤ sInf (radSet x) + 1 / ((k : ℝ) + 1) := by
    intro k x hx
    have hlt : sInf (radSet x) < sInf (radSet x) + 1 / ((k : ℝ) + 1) := by
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨φ, hφ, rfl⟩, hφlt⟩ := (csInf_lt_iff (hrad_bdd x hx) (hrad_ne x)).mp hlt
    exact ⟨φ, hφ, hφlt.le⟩
  let tower : ℕ → {ψ : ℕ → ℕ // StrictMono ψ ∧ IsBounded (range (u₀ ∘ ψ))} :=
    Nat.rec ⟨id, strictMono_id, hu₀⟩ fun k p ↦
      ⟨p.1 ∘ (hstep k (u₀ ∘ p.1) p.2.2).choose,
        p.2.1.comp (hstep k (u₀ ∘ p.1) p.2.2).choose_spec.1,
        hu₀.subset (range_comp_subset_range _ u₀)⟩
  let ψ : ℕ → ℕ → ℕ := fun k ↦ (tower k).1
  have hψ_sm : ∀ k, StrictMono (ψ k) := fun k ↦ (tower k).2.1
  have hψ_bdd : ∀ k, IsBounded (range (u₀ ∘ ψ k)) := fun k ↦ (tower k).2.2
  let δ : ℕ → ℕ := fun n ↦ ψ n n
  have hδ_succ : ∀ n, δ n < δ (n + 1) := fun n ↦ by
    let φn := (hstep n (u₀ ∘ ψ n) (hψ_bdd n)).choose
    have hφn : StrictMono φn := (hstep n (u₀ ∘ ψ n) (hψ_bdd n)).choose_spec.1
    change ψ n n < ψ n (φn (n + 1))
    exact hψ_sm n (lt_of_lt_of_le (Nat.lt_succ_self n) (hφn.id_le (n + 1)))
  have hδ : StrictMono δ := strictMono_nat_of_lt_succ hδ_succ
  have htail : ∀ k j : ℕ, ∃ f : ℕ → ℕ, StrictMono f ∧ ψ (k + j) = ψ k ∘ f := by
    intro k j
    induction j with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ m ih =>
      obtain ⟨f, hf, hEq⟩ := ih
      let φ := (hstep (k + m) (u₀ ∘ ψ (k + m)) (hψ_bdd (k + m))).choose
      have hφ : StrictMono φ := (hstep (k + m) (u₀ ∘ ψ (k + m)) (hψ_bdd (k + m))).choose_spec.1
      refine ⟨f ∘ φ, hf.comp hφ, ?_⟩
      change ψ (k + m) ∘ φ = ψ k ∘ (f ∘ φ)
      rw [hEq, Function.comp_assoc]
  refine ⟨δ, hδ, fun σ hσ ↦ le_antisymm
    (asymptoticRadiusOn_comp_le hDne (hu₀.subset (range_comp_subset_range δ u₀)) hσ) ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let α : ℕ → ℕ := fun j ↦ (htail (k + 1) j).choose (k + 1 + j)
  have hα_eq : ∀ j, ψ (k + 1) (α j) = δ (k + 1 + j) := fun j ↦ by
    have hEq := (htail (k + 1) j).choose_spec.2
    exact congrArg (fun g ↦ g (k + 1 + j)) hEq.symm
  have hα_sm : StrictMono α := strictMono_nat_of_lt_succ fun j ↦
    (hψ_sm (k + 1)).lt_iff_lt.mp (by rw [hα_eq j, hα_eq (j + 1)]; exact hδ_succ (k + 1 + j))
  let α₀ : ℕ → ℕ := fun j ↦ (htail k j).choose (k + j)
  have hα₀_eq : ∀ j, ψ k (α₀ j) = δ (k + j) := fun j ↦ by
    have hEq := (htail k j).choose_spec.2
    exact congrArg (fun g ↦ g (k + j)) hEq.symm
  have hα₀_sm : StrictMono α₀ := strictMono_nat_of_lt_succ fun j ↦
    (hψ_sm k).lt_iff_lt.mp (by rw [hα₀_eq j, hα₀_eq (j + 1)]; exact hδ_succ (k + j))
  let β : ℕ → ℕ := fun j ↦ α₀ (σ (k + j) - k)
  have hβ_sm : StrictMono β := strictMono_nat_of_lt_succ fun j ↦ by
    refine hα₀_sm ?_
    have hk_le : k ≤ σ (k + j) := le_trans (Nat.le_add_right k j) (hσ.id_le (k + j))
    have hlt : σ (k + j) < σ (k + (j + 1)) := hσ (by omega)
    omega
  have hβ_seq : (u₀ ∘ ψ k) ∘ β = fun j ↦ ((u₀ ∘ δ) ∘ σ) (k + j) := by
    ext j
    have hk_le : k ≤ σ (k + j) := le_trans (Nat.le_add_right k j) (hσ.id_le (k + j))
    change u₀ (ψ k (α₀ (σ (k + j) - k))) = u₀ (δ (σ (k + j)))
    rw [hα₀_eq (σ (k + j) - k), show k + (σ (k + j) - k) = σ (k + j) by omega]
  have hα_seq : (u₀ ∘ ψ (k + 1)) ∘ α = fun j ↦ (u₀ ∘ δ) (k + 1 + j) := by
    ext j; exact congrArg u₀ (hα_eq j)
  have hrad_le_sub : sInf (radSet (u₀ ∘ ψ k)) ≤ asymptoticRadiusOn D ((u₀ ∘ δ) ∘ σ) := by
    have hmem : asymptoticRadiusOn D ((u₀ ∘ ψ k) ∘ β) ∈ radSet (u₀ ∘ ψ k) := ⟨β, hβ_sm, rfl⟩
    calc sInf (radSet (u₀ ∘ ψ k))
        ≤ asymptoticRadiusOn D ((u₀ ∘ ψ k) ∘ β) := csInf_le (hrad_bdd _ (hψ_bdd k)) hmem
      _ = asymptoticRadiusOn D (fun j ↦ ((u₀ ∘ δ) ∘ σ) (k + j)) := by rw [hβ_seq]
      _ = asymptoticRadiusOn D ((u₀ ∘ δ) ∘ σ) := asymptoticRadiusOn_shift_add D ((u₀ ∘ δ) ∘ σ) k
  have hψ_succ_eq : u₀ ∘ ψ (k + 1) =
      (u₀ ∘ ψ k) ∘ (hstep k (u₀ ∘ ψ k) (hψ_bdd k)).choose := by
    ext j; rfl
  calc asymptoticRadiusOn D (u₀ ∘ δ)
      = asymptoticRadiusOn D (fun j ↦ (u₀ ∘ δ) (k + 1 + j)) :=
        (asymptoticRadiusOn_shift_add D (u₀ ∘ δ) (k + 1)).symm
    _ = asymptoticRadiusOn D ((u₀ ∘ ψ (k + 1)) ∘ α) := by rw [hα_seq]
    _ ≤ asymptoticRadiusOn D (u₀ ∘ ψ (k + 1)) :=
        asymptoticRadiusOn_comp_le hDne (hψ_bdd (k + 1)) hα_sm
    _ = asymptoticRadiusOn D ((u₀ ∘ ψ k) ∘ (hstep k (u₀ ∘ ψ k) (hψ_bdd k)).choose) := by
        rw [hψ_succ_eq]
    _ ≤ sInf (radSet (u₀ ∘ ψ k)) + 1 / ((k : ℝ) + 1) :=
        (hstep k (u₀ ∘ ψ k) (hψ_bdd k)).choose_spec.2
    _ ≤ asymptoticRadiusOn D ((u₀ ∘ δ) ∘ σ) + ε := by linarith

end AsymptoticHelpers

section FixedPointTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]
  [CompleteSpace E]

/-- **Lim's Fixed-Point Theorem** via Goebel's asymptotic-center proof: in a uniformly convex
real Banach space `E`, every compact-valued Hausdorff nonexpansive multivalued mapping
`S : D → K(D)` on a nonempty, closed, bounded, convex subset `D ⊆ E` admits a fixed point
`z ∈ D` with `z ∈ S z`. -/
theorem exists_fixedPt_of_isMultivaluedNonexpansiveOn {D : Set E} (hDne : D.Nonempty)
    (hDcl : IsClosed D) (hDconv : Convex ℝ D) (hDbdd : IsBounded D) {S : E → Set E}
    (hScmp : IsCompactValuedOn D S) (hSne : IsMultivaluedNonexpansiveOn D S) :
    (multivaluedFixedPtsOn D S).Nonempty := by
  classical
  have hDne' : D.Nonempty := hDne
  obtain ⟨x₀, hx₀⟩ := hDne
  have hScb : IsClosedBoundedValuedOn D S := hScmp.isClosedBoundedValuedOn
  have hex_approx : ∀ n : ℕ, ∃ x ∈ D, ∃ y ∈ S x,
      x = (1 - (1 - 1 / ((n : ℝ) + 2))) • x₀ + (1 - 1 / ((n : ℝ) + 2)) • y := by
    intro n
    let t : ℝ := 1 - 1 / ((n : ℝ) + 2)
    have ht₀ : 0 ≤ t := by
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have ht₁ : t < 1 := by
      have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    let F : D → Set D := fun x ↦ Subtype.val ⁻¹' ((fun y ↦ (1 - t) • x₀ + t • y) '' S x.1)
    have hF_sub : ∀ x : D,
        (fun y ↦ (1 - t) • x₀ + t • y) '' S x.1 ⊆ Set.range (Subtype.val : D → E) := by
      intro x z hz
      rcases hz with ⟨y, hy, rfl⟩
      exact ⟨⟨_, hDconv hx₀ (hScmp.subset x.2 hy) (sub_nonneg.mpr ht₁.le) ht₀
        (sub_add_cancel 1 t)⟩, rfl⟩
    have hF_img : ∀ x : D, Subtype.val '' F x = (fun y ↦ (1 - t) • x₀ + t • y) '' S x.1 :=
      fun x ↦ Set.image_preimage_eq_iff.mpr (hF_sub x)
    have hF_cb : Metric.IsClosedBoundedValued F := by
      intro x
      have hcpt_img : IsCompact (Subtype.val '' F x) := by
        rw [hF_img x]
        exact (hScmp.isCompact x.2).image (continuous_const.add (continuous_const_smul t))
      have hcpt : IsCompact (F x) := Subtype.isCompact_iff.mpr hcpt_img
      have hne_img : (Subtype.val '' F x).Nonempty := by
        rw [hF_img x]
        exact (hScmp.nonempty x.2).image _
      have hne : (F x).Nonempty := by
        rcases hne_img with ⟨_, y, hy, rfl⟩
        exact ⟨y, hy⟩
      exact hcpt.isClosedBounded hne
    have hF_contr : Metric.IsMultivaluedContractionWith t F := by
      refine ⟨hF_cb, ht₀, ht₁, fun x y ↦ ?_⟩
      have htr : Isometry (fun z : E ↦ (1 - t) • x₀ + z) := fun a b ↦ by
        simp [edist_dist, dist_eq_norm]
      calc Metric.hausdorffDist (F x) (F y)
          = Metric.hausdorffDist (Subtype.val '' F x) (Subtype.val '' F y) :=
            (Metric.hausdorffDist_image isometry_subtype_coe).symm
        _ = Metric.hausdorffDist ((fun z ↦ (1 - t) • x₀ + z) '' ((t • ·) '' S x.1))
              ((fun z ↦ (1 - t) • x₀ + z) '' ((t • ·) '' S y.1)) := by
            rw [hF_img x, hF_img y, Set.image_image, Set.image_image]
        _ = Metric.hausdorffDist ((t • ·) '' S x.1) ((t • ·) '' S y.1) :=
            Metric.hausdorffDist_image htr
        _ = t * Metric.hausdorffDist (S x.1) (S y.1) := hausdorffDist_smul_of_nonneg ht₀ _ _
        _ ≤ t * ‖x.1 - y.1‖ := mul_le_mul_of_nonneg_left (hSne x.2 y.2) ht₀
        _ = t * dist x y := by rw [← dist_eq_norm]; rfl
    have : Nonempty D := ⟨⟨x₀, hx₀⟩⟩
    have : CompleteSpace D := hDcl.isComplete.completeSpace_coe
    obtain ⟨u, hu⟩ := hF_contr.exists_fixedPt
    rw [Function.isMultivaluedFixedPt_iff] at hu
    rcases hu with ⟨y, hy, hyu⟩
    exact ⟨u.1, u.2, y, hy, hyu.symm⟩
  choose u huD y hyS huy using hex_approx
  have hu_bdd : IsBounded (range u) := hDbdd.subset (range_subset_iff.mpr huD)
  have hu_inf : Tendsto (fun n ↦ Metric.infDist (u n) (S (u n))) atTop (nhds 0) := by
    have hbound : ∀ n : ℕ, Metric.infDist (u n) (S (u n)) ≤
        (1 / ((n : ℝ) + 2)) * Metric.diam D := by
      intro n
      have hsub : u n - y n = (1 / ((n : ℝ) + 2)) • (x₀ - y n) := by
        rw [huy n]; module
      calc Metric.infDist (u n) (S (u n))
          ≤ dist (u n) (y n) := Metric.infDist_le_dist_of_mem (hyS n)
        _ = ‖u n - y n‖ := dist_eq_norm _ _
        _ = ‖(1 / ((n : ℝ) + 2)) • (x₀ - y n)‖ := by rw [hsub]
        _ = (1 / ((n : ℝ) + 2)) * dist x₀ (y n) := by
            rw [norm_smul_of_nonneg (by positivity), dist_eq_norm]
        _ ≤ (1 / ((n : ℝ) + 2)) * Metric.diam D := by
            gcongr
            exact Metric.dist_le_diam_of_mem hDbdd hx₀ (hScmp.subset (huD n) (hyS n))
    have ht0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) * Metric.diam D) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ ↦ (1 / (((n + 1 : ℕ) : ℝ) + 1)) * Metric.diam D)
          atTop (nhds (0 * Metric.diam D)) :=
        (h1.comp (tendsto_add_atTop_nat 1)).mul_const (Metric.diam D)
      have h3 : (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) * Metric.diam D) =
          fun n : ℕ ↦ (1 / (((n + 1 : ℕ) : ℝ) + 1)) * Metric.diam D := by
        ext n; push_cast; ring_nf
      rw [h3]
      simpa using h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
      (fun _ ↦ Metric.infDist_nonneg) hbound
  obtain ⟨δ, hδ, hreg⟩ := exists_strictMono_asymptoticRadiusOn_subseq_eq hDne' hu_bdd
  let w : ℕ → E := u ∘ δ
  have hwD : ∀ n, w n ∈ D := fun n ↦ huD (δ n)
  have hwbdd : IsBounded (range w) := hu_bdd.subset (range_comp_subset_range δ u)
  have hw_inf : Tendsto (fun n ↦ Metric.infDist (w n) (S (w n))) atTop (nhds 0) :=
    hu_inf.comp hδ.tendsto_atTop
  let z : E := asymptoticCenter hDne' hDcl hDconv hwbdd
  have hzD : z ∈ D := asymptoticCenter_mem hDne' hDcl hDconv hwbdd
  have hp_ex : ∀ n : ℕ, ∃ p ∈ S (w n), Metric.infDist (w n) (S (w n)) = dist (w n) p :=
    fun n ↦ (hScmp.isCompact (hwD n)).exists_infDist_eq_dist (hScmp.nonempty (hwD n)) (w n)
  choose p hpS hpinf using hp_ex
  have hq_ex : ∀ n : ℕ, ∃ q ∈ S z, Metric.infDist (p n) (S z) = dist (p n) q :=
    fun n ↦ (hScmp.isCompact hzD).exists_infDist_eq_dist (hScmp.nonempty hzD) (p n)
  choose q hqSz hqinf using hq_ex
  obtain ⟨qStar, hqStar_mem, σ, hσ, hqtend⟩ := (hScmp.isCompact hzD).tendsto_subseq hqSz
  have hqStarD : qStar ∈ D := hScmp.subset hzD hqStar_mem
  let v : ℕ → E := w ∘ σ
  have hvbdd : IsBounded (range v) := hwbdd.subset (range_comp_subset_range σ w)
  have hv_q_le : asymptoticRadiusFun v qStar ≤ asymptoticRadiusFun v z := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ :=
      Metric.tendsto_atTop.mp (hw_inf.comp hσ.tendsto_atTop) (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hqtend (ε / 3) (by positivity)
    obtain ⟨N₃, hN₃⟩ := exists_forall_norm_sub_le_add' hvbdd z (by positivity : 0 < ε / 3)
    refine asymptoticRadiusFun_le'
      (by linarith [asymptoticRadiusFun_nonneg hvbdd z]) ⟨max N₁ (max N₂ N₃), fun k hk ↦ ?_⟩
    have hk₁ : ‖w (σ k) - p (σ k)‖ ≤ ε / 3 := by
      have hd := hN₁ k ((le_max_left _ _).trans hk)
      change dist (Metric.infDist (w (σ k)) (S (w (σ k)))) 0 < ε / 3 at hd
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg, hpinf (σ k),
        dist_eq_norm] at hd
      exact hd.le
    have hk₂ : ‖q (σ k) - qStar‖ ≤ ε / 3 := by
      have hd := hN₂ k (((le_max_left _ _).trans (le_max_right _ _)).trans hk)
      rw [dist_eq_norm] at hd
      exact hd.le
    have hk₃ : ‖v k - z‖ ≤ asymptoticRadiusFun v z + ε / 3 :=
      hN₃ k (((le_max_right _ _).trans (le_max_right _ _)).trans hk)
    have hmid : ‖p (σ k) - q (σ k)‖ ≤ ‖v k - z‖ := by
      calc ‖p (σ k) - q (σ k)‖
          = dist (p (σ k)) (q (σ k)) := (dist_eq_norm _ _).symm
        _ = Metric.infDist (p (σ k)) (S z) := (hqinf (σ k)).symm
        _ ≤ Metric.hausdorffDist (S (w (σ k))) (S z) :=
            (hScb.isClosedBounded (hwD (σ k))).infDist_le_hausdorffDist_of_mem
              (hScb.isClosedBounded hzD) (hpS (σ k))
        _ ≤ ‖w (σ k) - z‖ := hSne (hwD (σ k)) hzD
    calc ‖v k - qStar‖
        = ‖(w (σ k) - p (σ k)) + (p (σ k) - q (σ k)) + (q (σ k) - qStar)‖ := by
          have hv_eq : v k = w (σ k) := rfl
          rw [hv_eq]
          congr 1
          abel
      _ ≤ ‖w (σ k) - p (σ k)‖ + ‖p (σ k) - q (σ k)‖ + ‖q (σ k) - qStar‖ := norm_add₃_le
      _ ≤ ε / 3 + (asymptoticRadiusFun v z + ε / 3) + ε / 3 := by linarith
      _ = asymptoticRadiusFun v z + ε := by ring
  have hv_z_le : asymptoticRadiusFun v z ≤ asymptoticRadiusFun w z :=
    asymptoticRadiusFun_comp_le hwbdd hσ z
  have hchain : asymptoticRadiusOn D v ≤ asymptoticRadiusFun v qStar ∧
      asymptoticRadiusFun v qStar ≤ asymptoticRadiusFun v z ∧
      asymptoticRadiusFun v z ≤ asymptoticRadiusOn D v := by
    refine ⟨asymptoticRadiusOn_le' hvbdd hqStarD, hv_q_le, ?_⟩
    calc asymptoticRadiusFun v z
        ≤ asymptoticRadiusFun w z := hv_z_le
      _ = asymptoticRadiusOn D w := asymptoticRadiusFun_asymptoticCenter hDne' hDcl hDconv hwbdd
      _ = asymptoticRadiusOn D v := (hreg σ hσ).symm
  have hq_eq : qStar = asymptoticCenter hDne' hDcl hDconv hvbdd :=
    eq_asymptoticCenter_of_mem_of_eq hDne' hDcl hDconv hvbdd hqStarD
      (le_antisymm (hchain.2.1.trans hchain.2.2) hchain.1)
  have hz_eq : z = asymptoticCenter hDne' hDcl hDconv hvbdd :=
    eq_asymptoticCenter_of_mem_of_eq hDne' hDcl hDconv hvbdd hzD
      (le_antisymm hchain.2.2 (hchain.1.trans hchain.2.1))
  exact ⟨z, hzD, (hq_eq.trans hz_eq.symm) ▸ hqStar_mem⟩

/-- **Fixed-point existence for compact-valued $b$-enriched multivalued nonexpansive mappings**:
in a uniformly convex real Banach space `E`, every compact-valued $b$-enriched multivalued
nonexpansive mapping `T : D → K(D)` on a nonempty, closed, bounded, convex subset `D ⊆ E` admits
at least one fixed point `x ∈ D` with `x ∈ T x`. -/
theorem exists_fixedPt_of_isEnrichedMultivaluedNonexpansiveOn {D : Set E} (hDne : D.Nonempty)
    (hDcl : IsClosed D) (hDconv : Convex ℝ D) (hDbdd : IsBounded D) {b : ℝ} {T : E → Set E}
    (hTcmp : IsCompactValuedOn D T) (hT : IsEnrichedMultivaluedNonexpansiveWithOn b D T) :
    (multivaluedFixedPtsOn D T).Nonempty := by
  have hb1 : 0 < b + 1 := by linarith [hT.nonneg]
  have hμIcc : (1 / (b + 1)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith [hT.nonneg]) hb1.le⟩
  have hμne : (1 / (b + 1)) ≠ 0 := by positivity
  rw [← multivaluedFixedPtsOn_averagedSetMap hμne D T]
  exact exists_fixedPt_of_isMultivaluedNonexpansiveOn hDne hDcl hDconv hDbdd
    (isCompactValuedOn_averagedSetMap hDconv hμIcc hTcmp)
    hT.isMultivaluedNonexpansiveOn_averagedSetMap

end FixedPointTheorems

end FixedPointExistence

/-! ### Closedness and Convexity of the Fixed-Point Set -/

section FixedPointClosedConvex

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `D ⊆ E` is closed and convex and `T : D → CB(D)` is $b$-enriched multivalued
nonexpansive on `D`, then `multivaluedFixedPtsOn D T` is closed in `E`. -/
theorem isClosed_fixedPts_of_isEnrichedMultivaluedNonexpansiveOn {D : Set E} (hDcl : IsClosed D)
    (hDconv : Convex ℝ D) {b : ℝ} {T : E → Set E} (hTcb : IsClosedBoundedValuedOn D T)
    (hT : IsEnrichedMultivaluedNonexpansiveWithOn b D T) :
    IsClosed (multivaluedFixedPtsOn D T) := by
  have hb1 : 0 < b + 1 := by linarith [hT.nonneg]
  have hμIcc : (1 / (b + 1)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith [hT.nonneg]) hb1.le⟩
  have hμne : (1 / (b + 1)) ≠ 0 := by positivity
  let S : E → Set E := averagedSetMap (1 / (b + 1)) T
  have hScb : IsClosedBoundedValuedOn D S :=
    isClosedBoundedValuedOn_averagedSetMap hDconv hμIcc hμne hTcb
  have hSne : IsMultivaluedNonexpansiveOn D S := hT.isMultivaluedNonexpansiveOn_averagedSetMap
  rw [← multivaluedFixedPtsOn_averagedSetMap hμne D T, ← closure_subset_iff_isClosed]
  intro x hx
  have hxD : x ∈ D := (hDcl.closure_eq ▸ closure_mono (multivaluedFixedPtsOn_subset D S)) hx
  refine ⟨hxD, (hScb.isClosedBounded hxD).mem_iff_infDist_zero.mpr ?_⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
  obtain ⟨p, hpF, hxp⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (by positivity)
  rw [zero_add]
  calc Metric.infDist x (S x)
      ≤ Metric.infDist p (S x) + dist x p := Metric.infDist_le_infDist_add_dist
    _ ≤ Metric.hausdorffDist (S p) (S x) + dist x p :=
        add_le_add ((hScb.isClosedBounded hpF.1).infDist_le_hausdorffDist_of_mem
          (hScb.isClosedBounded hxD) hpF.2) le_rfl
    _ ≤ ‖p - x‖ + dist x p := add_le_add (hSne hpF.1 hxD) le_rfl
    _ = 2 * dist x p := by rw [← dist_eq_norm, dist_comm p x]; ring
    _ ≤ ε := by linarith

end Closed

section StrictConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]

/-- In a strictly convex real normed space `E`, if `D ⊆ E` is convex and `T : D → CB(D)` is
$b$-enriched multivalued nonexpansive on `D` satisfying the endpoint condition `T p = {p}` for
every fixed point `p ∈ multivaluedFixedPtsOn D T`, then `multivaluedFixedPtsOn D T` is convex. -/
theorem convex_fixedPts_of_isEnrichedMultivaluedNonexpansiveOn {D : Set E} (hDconv : Convex ℝ D)
    {b : ℝ} {T : E → Set E} (hTcb : IsClosedBoundedValuedOn D T)
    (hT : IsEnrichedMultivaluedNonexpansiveWithOn b D T)
    (hEnd : ∀ p ∈ multivaluedFixedPtsOn D T, T p = {p}) :
    Convex ℝ (multivaluedFixedPtsOn D T) := by
  have hb1 : 0 < b + 1 := by linarith [hT.nonneg]
  have hμIcc : (1 / (b + 1)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith [hT.nonneg]) hb1.le⟩
  have hμne : (1 / (b + 1)) ≠ 0 := by positivity
  let S : E → Set E := averagedSetMap (1 / (b + 1)) T
  have hScb : IsClosedBoundedValuedOn D S :=
    isClosedBoundedValuedOn_averagedSetMap hDconv hμIcc hμne hTcb
  have hSne : IsMultivaluedNonexpansiveOn D S := hT.isMultivaluedNonexpansiveOn_averagedSetMap
  have hEndS : ∀ p ∈ multivaluedFixedPtsOn D S, S p = {p} := fun p hp ↦ by
    rw [multivaluedFixedPtsOn_averagedSetMap hμne] at hp
    have hTp : T p = {p} := hEnd p hp
    ext z
    simp only [S, averagedSetMap_apply, hTp, mem_image, mem_singleton_iff]
    exact ⟨fun ⟨_, hy, hyz⟩ ↦ by subst hy; rw [← hyz]; module,
      fun h ↦ ⟨p, rfl, by rw [h]; module⟩⟩
  rw [← multivaluedFixedPtsOn_averagedSetMap hμne D T]
  intro p₁ hp₁ p₂ hp₂ a b₀ ha hb₀ hab
  have hqD : a • p₁ + b₀ • p₂ ∈ D := hDconv hp₁.1 hp₂.1 ha hb₀ hab
  refine ⟨hqD, ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1' : b₀ = 1 := by linarith
    simpa [hb1'] using hp₂.2
  rcases eq_or_lt_of_le hb₀ with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simpa [ha1] using hp₁.2
  set q : E := a • p₁ + b₀ • p₂
  obtain ⟨z, hz⟩ := hScb.nonempty hqD
  have hdist_le : ∀ p ∈ multivaluedFixedPtsOn D S, ‖z - p‖ ≤ ‖q - p‖ := fun p hp ↦ by
    calc ‖z - p‖
        = dist z p := (dist_eq_norm _ _).symm
      _ = Metric.infDist z (S p) := by rw [hEndS p hp, Metric.infDist_singleton]
      _ ≤ Metric.hausdorffDist (S q) (S p) :=
          (hScb.isClosedBounded hqD).infDist_le_hausdorffDist_of_mem
            (hScb.isClosedBounded hp.1) hz
      _ ≤ ‖q - p‖ := hSne hqD hp.1
  have hqp₁ : q - p₁ = b₀ • (p₂ - p₁) := by
    calc q - p₁ = a • p₁ + b₀ • p₂ - (a + b₀) • p₁ := by rw [hab, one_smul]
      _ = b₀ • (p₂ - p₁) := by rw [add_smul, smul_sub]; abel
  have hp₂q : p₂ - q = a • (p₂ - p₁) := by
    calc p₂ - q = (a + b₀) • p₂ - (a • p₁ + b₀ • p₂) := by rw [hab, one_smul]
      _ = a • (p₂ - p₁) := by rw [add_smul, smul_sub]; abel
  set u : E := a⁻¹ • (p₂ - z)
  set v : E := b₀⁻¹ • (z - p₁)
  have hu : ‖u‖ ≤ ‖p₂ - p₁‖ := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr ha_pos.le), norm_sub_rev p₂ z]
    calc a⁻¹ * ‖z - p₂‖ ≤ a⁻¹ * ‖q - p₂‖ := by gcongr; exact hdist_le p₂ hp₂
      _ = a⁻¹ * (a * ‖p₂ - p₁‖) := by rw [norm_sub_rev q p₂, hp₂q, norm_smul_of_nonneg ha_pos.le]
      _ = ‖p₂ - p₁‖ := inv_mul_cancel_left₀ ha_pos.ne' _
  have hv : ‖v‖ ≤ ‖p₂ - p₁‖ := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hb_pos.le)]
    calc b₀⁻¹ * ‖z - p₁‖ ≤ b₀⁻¹ * ‖q - p₁‖ := by gcongr; exact hdist_le p₁ hp₁
      _ = b₀⁻¹ * (b₀ * ‖p₂ - p₁‖) := by rw [hqp₁, norm_smul_of_nonneg hb_pos.le]
      _ = ‖p₂ - p₁‖ := inv_mul_cancel_left₀ hb_pos.ne' _
  have hcomb : a • u + b₀ • v = p₂ - p₁ := by
    dsimp [u, v]
    rw [smul_inv_smul₀ ha_pos.ne', smul_inv_smul₀ hb_pos.ne', sub_add_sub_cancel]
  have huv : u = v := by
    by_contra hne
    have hlt := norm_combo_lt_of_ne hu hv hne ha_pos hb_pos hab
    rw [hcomb] at hlt
    exact lt_irrefl _ hlt
  have hv_eq : v = p₂ - p₁ :=
    calc v = (a + b₀) • v := by rw [hab, one_smul]
      _ = a • u + b₀ • v := by rw [add_smul, huv]
      _ = p₂ - p₁ := hcomb
  have hz_eq : z - p₁ = q - p₁ := by
    rw [hqp₁, ← hv_eq]
    exact (smul_inv_smul₀ hb_pos.ne' _).symm
  have hzq : z = q := sub_left_inj.mp hz_eq
  exact hzq ▸ hz

/-- In a strictly convex real normed space `E`, if `D ⊆ E` is closed and convex and
`T : D → CB(D)` is $b$-enriched multivalued nonexpansive on `D` with `T p = {p}` for all
`p ∈ multivaluedFixedPtsOn D T`, then `multivaluedFixedPtsOn D T` is closed and convex. -/
theorem isClosed_and_convex_fixedPts_of_isEnrichedMultivaluedNonexpansiveOn {D : Set E}
    (hDcl : IsClosed D) (hDconv : Convex ℝ D) {b : ℝ} {T : E → Set E}
    (hTcb : IsClosedBoundedValuedOn D T) (hT : IsEnrichedMultivaluedNonexpansiveWithOn b D T)
    (hEnd : ∀ p ∈ multivaluedFixedPtsOn D T, T p = {p}) :
    IsClosed (multivaluedFixedPtsOn D T) ∧ Convex ℝ (multivaluedFixedPtsOn D T) :=
  ⟨isClosed_fixedPts_of_isEnrichedMultivaluedNonexpansiveOn hDcl hDconv hTcb hT,
    convex_fixedPts_of_isEnrichedMultivaluedNonexpansiveOn hDconv hTcb hT hEnd⟩

end StrictConvex

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a real Hilbert space `H`, if `D ⊆ H` is closed and convex and `T : D → K(D)` is a
$b$-enriched multivalued nonexpansive mapping with `T p = {p}` for each
`p ∈ multivaluedFixedPtsOn D T`, then `multivaluedFixedPtsOn D T` is closed and convex. -/
theorem isClosed_and_convex_fixedPts_hilbert {D : Set H} (hDcl : IsClosed D) (hDconv : Convex ℝ D)
    {b : ℝ} {T : H → Set H} (hTcmp : IsCompactValuedOn D T)
    (hT : IsEnrichedMultivaluedNonexpansiveWithOn b D T)
    (hEnd : ∀ p ∈ multivaluedFixedPtsOn D T, T p = {p}) :
    IsClosed (multivaluedFixedPtsOn D T) ∧ Convex ℝ (multivaluedFixedPtsOn D T) := by
  have : StrictConvexSpace ℝ H :=
    @strictConvexSpace_of_uniformConvexSpace H _ _ (uniformConvexSpace_of_hilbert H)
  exact isClosed_and_convex_fixedPts_of_isEnrichedMultivaluedNonexpansiveOn hDcl hDconv
    hTcmp.isClosedBoundedValuedOn hT hEnd

end Hilbert

end FixedPointClosedConvex

end Papers.arxiv_2503_23309
