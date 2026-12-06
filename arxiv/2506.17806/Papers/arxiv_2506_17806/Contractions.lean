module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arsalan Hojjat Ansari, Olaoluwa Jeremiah
   Omidire, "Convergence of C-Class Enriched Hardy-Rogers Contractions in some Banach Spaces",
   arXiv:2506.17806v1, https://arxiv.org/abs/2506.17806v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17806.ControlFunctions

/-!
# Enriched Hardy–Rogers and Jungck-Type $C$-Class Contractions

Definitions, accessor APIs, reduction theorems, and concrete non-vacuity and separation
witnesses on $\mathbb{R}$ for enriched Hardy–Rogers contractions, enriched Jungck-type
Hardy–Rogers contractions, and their $C$-class generalizations in real normed spaces, formalizing
the contraction conditions of Ansari and Omidire, *Convergence of $C$-class Enriched Hardy–Rogers
Contractions in Some Banach Spaces* (`arXiv:2506.17806`).

## Main declarations

- `Papers.arxiv_2506_17806.IsEnrichedHardyRogersContraction`: enriched Hardy–Rogers contractions
  on real normed spaces with `_def`, `@[grind =] _iff`, and field accessors.
- `Papers.arxiv_2506_17806.IsEnrichedJungckHardyRogersContraction`: enriched Jungck-type
  Hardy–Rogers contractions for commuting pairs $(S, P)$ with `_def`, `@[grind =] _iff`, and
  field accessors.
- `Papers.arxiv_2506_17806.IsEnrichedHardyRogersCClassContraction`: $C$-class enriched
  Hardy–Rogers contractions with `_def`, `@[grind =] _iff`, accessors, and `.norm_le`.
- `Papers.arxiv_2506_17806.IsEnrichedJungckHardyRogersCClassContraction`: $C$-class enriched
  Jungck-type Hardy–Rogers contractions with `_def`, `@[grind =] _iff`, accessors, and `.norm_le`.
- `Papers.arxiv_2506_17806.IsEnrichedHardyRogersContraction.cClass_const_mul`,
  `Papers.arxiv_2506_17806.IsEnrichedHardyRogersContraction.exists_cClass`,
  `Papers.arxiv_2506_17806.IsEnrichedJungckHardyRogersContraction.cClass_const_mul`,
  `Papers.arxiv_2506_17806.IsEnrichedJungckHardyRogersContraction.exists_cClass`:
  reduction theorems embedding ordinary enriched contractions into the $C$-class framework.
- `Papers.arxiv_2506_17806.isEnrichedHardyRogersCClassContraction_neg`,
  `Papers.arxiv_2506_17806.isEnrichedJungckHardyRogersCClassContraction_three_neg`,
  `Papers.arxiv_2506_17806.not_exists_isEnrichedHardyRogersCClassContraction_add_one`:
  non-vacuity and separation witnesses on $\mathbb{R}$.

## Source correspondence

- `MANUSCRIPT_ANSARI_OMIDIRE__1_.tex`:
  - Section 2, Definition 2.9 and equation (2.1) (lines 207–219):
    `Papers.arxiv_2506_17806.IsEnrichedHardyRogersContraction`.
  - Section 2, Definition 2.10 and equation (2.2) (lines 221–235):
    `Papers.arxiv_2506_17806.IsEnrichedJungckHardyRogersContraction`.
  - Section 3, Definition 3.1 and equation (3.1) (lines 265–282):
    `Papers.arxiv_2506_17806.IsEnrichedHardyRogersCClassContraction`.
  - Section 3, Definition 3.2 and equation (3.2) (lines 284–301):
    `Papers.arxiv_2506_17806.IsEnrichedJungckHardyRogersCClassContraction`.
  - Section 3, Remark 3.3 (lines 302–307):
    `Papers.arxiv_2506_17806.IsEnrichedHardyRogersContraction.cClass_const_mul`,
    `Papers.arxiv_2506_17806.IsEnrichedHardyRogersContraction.exists_cClass`,
    `Papers.arxiv_2506_17806.IsEnrichedJungckHardyRogersContraction.cClass_const_mul`,
    `Papers.arxiv_2506_17806.IsEnrichedJungckHardyRogersContraction.exists_cClass`.
-/

public section

namespace Papers.arxiv_2506_17806

open Metric

private lemma sum5_nonneg {c : Fin 5 → ℝ} (hc : ∀ i, 0 ≤ c i)
    {a0 a1 a2 a3 a4 : ℝ} (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) :
    0 ≤ c 0 * a0 + c 1 * a1 + c 2 * a2 + c 3 * a3 + c 4 * a4 := by
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hc3 := hc 3
  have hc4 := hc 4
  positivity

private lemma unitWeights_nonneg (i : Fin 5) :
    0 ≤ (![1, 0, 0, 0, 0] : Fin 5 → ℝ) i := by
  fin_cases i <;> norm_num

private lemma unitWeights_sum :
    ∑ i, (![1, 0, 0, 0, 0] : Fin 5 → ℝ) i = 1 := by
  rw [Fin.sum_univ_five]
  norm_num

private lemma div_sum_nonneg {c : Fin 5 → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hsum : 0 < ∑ j, c j) (i : Fin 5) :
    0 ≤ c i / ∑ j, c j :=
  div_nonneg (hc i) hsum.le

private lemma sum_div_self_eq_one {c : Fin 5 → ℝ} (hsum : 0 < ∑ j, c j) :
    ∑ i, c i / ∑ j, c j = 1 := by
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, mul_inv_cancel₀ hsum.ne']

private lemma mul_sum5_div {c : Fin 5 → ℝ} (hsum : 0 < ∑ j, c j)
    (a0 a1 a2 a3 a4 : ℝ) :
    (∑ j, c j) * ((c 0 / ∑ j, c j) * a0 + (c 1 / ∑ j, c j) * a1 +
      (c 2 / ∑ j, c j) * a2 + (c 3 / ∑ j, c j) * a3 + (c 4 / ∑ j, c j) * a4) =
      c 0 * a0 + c 1 * a1 + c 2 * a2 + c 3 * a3 + c 4 * a4 := by
  simp only [mul_add, ← mul_assoc, mul_div_cancel₀ _ hsum.ne']

private lemma sum5_zero_of_sum_eq_zero {c : Fin 5 → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hsum : ∑ i, c i = 0) (a0 a1 a2 a3 a4 : ℝ) :
    c 0 * a0 + c 1 * a1 + c 2 * a2 + c 3 * a3 + c 4 * a4 = 0 := by
  have hcz : ∀ i, c i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hc j).mp hsum i (Finset.mem_univ i)
  simp [hcz]

section EnrichedHardyRogers

/-- A mapping $P : Z \to Z$ on a real normed space is an *enriched Hardy–Rogers contraction*
with parameter $\delta \ge 0$ and weights $c_0, \dots, c_4 \ge 0$ satisfying $\sum_{i=0}^4 c_i < 1$
if $\|\delta(u - v) + (P u - P v)\| \le c_0 \|u - v\| + c_1 \|u - P u\| + c_2 \|u - P v\| +
c_3 \|v - P u\| + c_4 \|v - P v\|$ for all $u, v \in Z$. -/
@[nolint defsWithUnderscore]
def IsEnrichedHardyRogersContraction {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (δ : ℝ) (c : Fin 5 → ℝ) (P : Z → Z) : Prop :=
  0 ≤ δ ∧ (∀ i, 0 ≤ c i) ∧ (∑ i, c i < 1) ∧
    ∀ u v : Z, ‖δ • (u - v) + (P u - P v)‖ ≤
      c 0 * ‖u - v‖ + c 1 * ‖u - P u‖ + c 2 * ‖u - P v‖ + c 3 * ‖v - P u‖ + c 4 * ‖v - P v‖

/-- Unfolding identity for `IsEnrichedHardyRogersContraction δ c P`. -/
lemma isEnrichedHardyRogersContraction_def {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (δ : ℝ) (c : Fin 5 → ℝ) (P : Z → Z) :
    IsEnrichedHardyRogersContraction δ c P =
      (0 ≤ δ ∧ (∀ i, 0 ≤ c i) ∧ (∑ i, c i < 1) ∧
        ∀ u v : Z, ‖δ • (u - v) + (P u - P v)‖ ≤
          c 0 * ‖u - v‖ + c 1 * ‖u - P u‖ + c 2 * ‖u - P v‖ +
            c 3 * ‖v - P u‖ + c 4 * ‖v - P v‖) := by
  rfl

/-- Unfolding characterization of `IsEnrichedHardyRogersContraction δ c P`. -/
@[grind =]
lemma isEnrichedHardyRogersContraction_iff {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {δ : ℝ} {c : Fin 5 → ℝ} {P : Z → Z} :
    IsEnrichedHardyRogersContraction δ c P ↔
      0 ≤ δ ∧ (∀ i, 0 ≤ c i) ∧ (∑ i, c i < 1) ∧
        ∀ u v : Z, ‖δ • (u - v) + (P u - P v)‖ ≤
          c 0 * ‖u - v‖ + c 1 * ‖u - P u‖ + c 2 * ‖u - P v‖ +
            c 3 * ‖v - P u‖ + c 4 * ‖v - P v‖ :=
  Iff.rfl

/-- The enrichment parameter $\delta$ of an enriched Hardy–Rogers contraction is nonnegative. -/
theorem IsEnrichedHardyRogersContraction.delta_nonneg {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {P : Z → Z}
    (h : IsEnrichedHardyRogersContraction δ c P) : 0 ≤ δ :=
  h.1

/-- Each weight $c_i$ of an enriched Hardy–Rogers contraction is nonnegative. -/
theorem IsEnrichedHardyRogersContraction.coeff_nonneg {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {P : Z → Z}
    (h : IsEnrichedHardyRogersContraction δ c P) (i : Fin 5) : 0 ≤ c i :=
  h.2.1 i

/-- The weights of an enriched Hardy–Rogers contraction have sum strictly less than $1$. -/
theorem IsEnrichedHardyRogersContraction.sum_coeff_lt_one {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {P : Z → Z}
    (h : IsEnrichedHardyRogersContraction δ c P) : ∑ i, c i < 1 :=
  h.2.2.1

/-- The contractive inequality of an enriched Hardy–Rogers contraction. -/
theorem IsEnrichedHardyRogersContraction.ineq {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {P : Z → Z}
    (h : IsEnrichedHardyRogersContraction δ c P) (u v : Z) :
    ‖δ • (u - v) + (P u - P v)‖ ≤
      c 0 * ‖u - v‖ + c 1 * ‖u - P u‖ + c 2 * ‖u - P v‖ + c 3 * ‖v - P u‖ + c 4 * ‖v - P v‖ :=
  h.2.2.2 u v

end EnrichedHardyRogers

section EnrichedJungckHardyRogers

/-- A pair $(S, P)$ of self-maps on a real normed space makes $P$ an *enriched Jungck-type
Hardy–Rogers contraction* with respect to $S$ (with parameters $\delta \ge 0$ and
$c_0, \dots, c_4 \ge 0$, $\sum_{i=0}^4 c_i < 1$) if $S$ and $P$ commute and
$\|\delta(S u - S v) + (P u - P v)\| \le c_0 \|S u - S v\| + c_1 \|S u - P u\| +
c_2 \|S u - P v\| + c_3 \|S v - P u\| + c_4 \|S v - P v\|$ for all $u, v \in Z$. -/
@[nolint defsWithUnderscore]
def IsEnrichedJungckHardyRogersContraction {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (δ : ℝ) (c : Fin 5 → ℝ) (S P : Z → Z) : Prop :=
  0 ≤ δ ∧ (∀ i, 0 ≤ c i) ∧ (∑ i, c i < 1) ∧ Function.Commute S P ∧
    ∀ u v : Z, ‖δ • (S u - S v) + (P u - P v)‖ ≤
      c 0 * ‖S u - S v‖ + c 1 * ‖S u - P u‖ + c 2 * ‖S u - P v‖ +
        c 3 * ‖S v - P u‖ + c 4 * ‖S v - P v‖

/-- Unfolding identity for `IsEnrichedJungckHardyRogersContraction δ c S P`. -/
lemma isEnrichedJungckHardyRogersContraction_def {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (δ : ℝ) (c : Fin 5 → ℝ) (S P : Z → Z) :
    IsEnrichedJungckHardyRogersContraction δ c S P =
      (0 ≤ δ ∧ (∀ i, 0 ≤ c i) ∧ (∑ i, c i < 1) ∧ Function.Commute S P ∧
        ∀ u v : Z, ‖δ • (S u - S v) + (P u - P v)‖ ≤
          c 0 * ‖S u - S v‖ + c 1 * ‖S u - P u‖ + c 2 * ‖S u - P v‖ +
            c 3 * ‖S v - P u‖ + c 4 * ‖S v - P v‖) := by
  rfl

/-- Unfolding characterization of `IsEnrichedJungckHardyRogersContraction δ c S P`. -/
@[grind =]
lemma isEnrichedJungckHardyRogersContraction_iff {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {S P : Z → Z} :
    IsEnrichedJungckHardyRogersContraction δ c S P ↔
      0 ≤ δ ∧ (∀ i, 0 ≤ c i) ∧ (∑ i, c i < 1) ∧ Function.Commute S P ∧
        ∀ u v : Z, ‖δ • (S u - S v) + (P u - P v)‖ ≤
          c 0 * ‖S u - S v‖ + c 1 * ‖S u - P u‖ + c 2 * ‖S u - P v‖ +
            c 3 * ‖S v - P u‖ + c 4 * ‖S v - P v‖ :=
  Iff.rfl

/-- The enrichment parameter $\delta$ of an enriched Jungck-type Hardy–Rogers contraction is
nonnegative. -/
theorem IsEnrichedJungckHardyRogersContraction.delta_nonneg {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {S P : Z → Z}
    (h : IsEnrichedJungckHardyRogersContraction δ c S P) : 0 ≤ δ :=
  h.1

/-- Each weight $c_i$ of an enriched Jungck-type Hardy–Rogers contraction is nonnegative. -/
theorem IsEnrichedJungckHardyRogersContraction.coeff_nonneg {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {S P : Z → Z}
    (h : IsEnrichedJungckHardyRogersContraction δ c S P) (i : Fin 5) : 0 ≤ c i :=
  h.2.1 i

/-- The weights of an enriched Jungck-type Hardy–Rogers contraction have sum strictly less than
$1$. -/
theorem IsEnrichedJungckHardyRogersContraction.sum_coeff_lt_one {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {S P : Z → Z}
    (h : IsEnrichedJungckHardyRogersContraction δ c S P) : ∑ i, c i < 1 :=
  h.2.2.1

/-- The operators $S$ and $P$ of an enriched Jungck-type Hardy–Rogers contraction commute. -/
theorem IsEnrichedJungckHardyRogersContraction.commute {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {S P : Z → Z}
    (h : IsEnrichedJungckHardyRogersContraction δ c S P) : Function.Commute S P :=
  h.2.2.2.1

/-- The contractive inequality of an enriched Jungck-type Hardy–Rogers contraction. -/
theorem IsEnrichedJungckHardyRogersContraction.ineq {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {S P : Z → Z}
    (h : IsEnrichedJungckHardyRogersContraction δ c S P) (u v : Z) :
    ‖δ • (S u - S v) + (P u - P v)‖ ≤
      c 0 * ‖S u - S v‖ + c 1 * ‖S u - P u‖ + c 2 * ‖S u - P v‖ +
        c 3 * ‖S v - P u‖ + c 4 * ‖S v - P v‖ :=
  h.2.2.2.2 u v

end EnrichedJungckHardyRogers

section EnrichedHardyRogersCClass

/-- A mapping $P : Z \to Z$ on a real normed space is an *enriched Hardy–Rogers $C$-class
contraction* with parameter $\delta \ge 0$, convex weights $c_0, \dots, c_4 \ge 0$ summing to $1$,
and control triple $(\psi, \varphi, G) \in \Psi \times \Phi_u \times \mathcal{C}$ if
$\psi(\|\delta(u - v) + (P u - P v)\|) \le G(\psi(R), \varphi(R))$ for all $u, v \in Z$, where
$R = c_0 \|u - v\| + c_1 \|u - P u\| + c_2 \|u - P v\| + c_3 \|v - P u\| + c_4 \|v - P v\|$. -/
@[nolint defsWithUnderscore]
def IsEnrichedHardyRogersCClassContraction {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (δ : ℝ) (c : Fin 5 → ℝ) (ψ φ : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (P : Z → Z) : Prop :=
  0 ≤ δ ∧ (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧
    IsAlteringDistance ψ ∧ IsAnsariControlPhi φ ∧ IsCClassFunction G ∧
    ∀ u v : Z,
      let R := c 0 * ‖u - v‖ + c 1 * ‖u - P u‖ + c 2 * ‖u - P v‖ +
        c 3 * ‖v - P u‖ + c 4 * ‖v - P v‖
      ψ ‖δ • (u - v) + (P u - P v)‖ ≤ G (ψ R) (φ R)

/-- Unfolding identity for `IsEnrichedHardyRogersCClassContraction δ c ψ φ G P`. -/
lemma isEnrichedHardyRogersCClassContraction_def {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (δ : ℝ) (c : Fin 5 → ℝ) (ψ φ : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (P : Z → Z) :
    IsEnrichedHardyRogersCClassContraction δ c ψ φ G P =
      (0 ≤ δ ∧ (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧
        IsAlteringDistance ψ ∧ IsAnsariControlPhi φ ∧ IsCClassFunction G ∧
        ∀ u v : Z,
          let R := c 0 * ‖u - v‖ + c 1 * ‖u - P u‖ + c 2 * ‖u - P v‖ +
            c 3 * ‖v - P u‖ + c 4 * ‖v - P v‖
          ψ ‖δ • (u - v) + (P u - P v)‖ ≤ G (ψ R) (φ R)) := by
  rfl

/-- Unfolding characterization of `IsEnrichedHardyRogersCClassContraction δ c ψ φ G P`. -/
@[grind =]
lemma isEnrichedHardyRogersCClassContraction_iff {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {P : Z → Z} :
    IsEnrichedHardyRogersCClassContraction δ c ψ φ G P ↔
      0 ≤ δ ∧ (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧
        IsAlteringDistance ψ ∧ IsAnsariControlPhi φ ∧ IsCClassFunction G ∧
        ∀ u v : Z,
          let R := c 0 * ‖u - v‖ + c 1 * ‖u - P u‖ + c 2 * ‖u - P v‖ +
            c 3 * ‖v - P u‖ + c 4 * ‖v - P v‖
          ψ ‖δ • (u - v) + (P u - P v)‖ ≤ G (ψ R) (φ R) :=
  Iff.rfl

/-- The enrichment parameter $\delta$ of an enriched Hardy–Rogers $C$-class contraction is
nonnegative. -/
theorem IsEnrichedHardyRogersCClassContraction.delta_nonneg {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {P : Z → Z}
    (h : IsEnrichedHardyRogersCClassContraction δ c ψ φ G P) : 0 ≤ δ :=
  h.1

/-- Each weight $c_i$ of an enriched Hardy–Rogers $C$-class contraction is nonnegative. -/
theorem IsEnrichedHardyRogersCClassContraction.coeff_nonneg {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {P : Z → Z}
    (h : IsEnrichedHardyRogersCClassContraction δ c ψ φ G P) (i : Fin 5) : 0 ≤ c i :=
  h.2.1 i

/-- The weights of an enriched Hardy–Rogers $C$-class contraction sum to $1$. -/
theorem IsEnrichedHardyRogersCClassContraction.sum_coeff_eq_one {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {P : Z → Z}
    (h : IsEnrichedHardyRogersCClassContraction δ c ψ φ G P) : ∑ i, c i = 1 :=
  h.2.2.1

/-- The gauge $\psi$ of an enriched Hardy–Rogers $C$-class contraction is an altering distance
function. -/
theorem IsEnrichedHardyRogersCClassContraction.isAlteringDistance {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {P : Z → Z}
    (h : IsEnrichedHardyRogersCClassContraction δ c ψ φ G P) : IsAlteringDistance ψ :=
  h.2.2.2.1

/-- The auxiliary control $\varphi$ of an enriched Hardy–Rogers $C$-class contraction belongs to
$\Phi_u$. -/
theorem IsEnrichedHardyRogersCClassContraction.isAnsariControlPhi {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {P : Z → Z}
    (h : IsEnrichedHardyRogersCClassContraction δ c ψ φ G P) : IsAnsariControlPhi φ :=
  h.2.2.2.2.1

/-- The control function $G$ of an enriched Hardy–Rogers $C$-class contraction is a $C$-class
function. -/
theorem IsEnrichedHardyRogersCClassContraction.isCClassFunction {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {P : Z → Z}
    (h : IsEnrichedHardyRogersCClassContraction δ c ψ φ G P) : IsCClassFunction G :=
  h.2.2.2.2.2.1

/-- The $C$-class contractive inequality of an enriched Hardy–Rogers $C$-class contraction. -/
theorem IsEnrichedHardyRogersCClassContraction.ineq {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {P : Z → Z}
    (h : IsEnrichedHardyRogersCClassContraction δ c ψ φ G P) (u v : Z) :
    ψ ‖δ • (u - v) + (P u - P v)‖ ≤
      G (ψ (c 0 * ‖u - v‖ + c 1 * ‖u - P u‖ + c 2 * ‖u - P v‖ +
          c 3 * ‖v - P u‖ + c 4 * ‖v - P v‖))
        (φ (c 0 * ‖u - v‖ + c 1 * ‖u - P u‖ + c 2 * ‖u - P v‖ +
          c 3 * ‖v - P u‖ + c 4 * ‖v - P v‖)) :=
  h.2.2.2.2.2.2 u v

/-- Direct norm bound recovered from an enriched Hardy–Rogers $C$-class contraction via
`le_of_apply_le_of_isAlteringDistance`. -/
theorem IsEnrichedHardyRogersCClassContraction.norm_le {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {P : Z → Z}
    (h : IsEnrichedHardyRogersCClassContraction δ c ψ φ G P) (u v : Z) :
    ‖δ • (u - v) + (P u - P v)‖ ≤
      c 0 * ‖u - v‖ + c 1 * ‖u - P u‖ + c 2 * ‖u - P v‖ + c 3 * ‖v - P u‖ + c 4 * ‖v - P v‖ :=
  le_of_apply_le_of_isAlteringDistance h.isCClassFunction h.isAlteringDistance
    h.isAnsariControlPhi (norm_nonneg _)
    (sum5_nonneg h.coeff_nonneg (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _))
    (h.ineq u v)

end EnrichedHardyRogersCClass

section EnrichedJungckHardyRogersCClass

/-- A pair $(S, P)$ of self-maps on a real normed space makes $P$ an *enriched Jungck-type
Hardy–Rogers $C$-class contraction* with respect to $S$ (with parameters $\delta \ge 0$, convex
weights $c_0, \dots, c_4 \ge 0$ summing to $1$, and control triple
$(\psi, \varphi, G) \in \Psi \times \Phi_u \times \mathcal{C}$) if $S$ and $P$ commute and
$\psi(\|\delta(S u - S v) + (P u - P v)\|) \le G(\psi(R), \varphi(R))$ for all $u, v \in Z$, where
$R = c_0 \|S u - S v\| + c_1 \|S u - P u\| + c_2 \|S u - P v\| + c_3 \|S v - P u\| +
c_4 \|S v - P v\|$. -/
@[nolint defsWithUnderscore]
def IsEnrichedJungckHardyRogersCClassContraction {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (δ : ℝ) (c : Fin 5 → ℝ) (ψ φ : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (S P : Z → Z) : Prop :=
  0 ≤ δ ∧ (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧
    IsAlteringDistance ψ ∧ IsAnsariControlPhi φ ∧ IsCClassFunction G ∧
    Function.Commute S P ∧
    ∀ u v : Z,
      let R := c 0 * ‖S u - S v‖ + c 1 * ‖S u - P u‖ + c 2 * ‖S u - P v‖ +
        c 3 * ‖S v - P u‖ + c 4 * ‖S v - P v‖
      ψ ‖δ • (S u - S v) + (P u - P v)‖ ≤ G (ψ R) (φ R)

/-- Unfolding identity for `IsEnrichedJungckHardyRogersCClassContraction δ c ψ φ G S P`. -/
lemma isEnrichedJungckHardyRogersCClassContraction_def {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (δ : ℝ) (c : Fin 5 → ℝ) (ψ φ : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (S P : Z → Z) :
    IsEnrichedJungckHardyRogersCClassContraction δ c ψ φ G S P =
      (0 ≤ δ ∧ (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧
        IsAlteringDistance ψ ∧ IsAnsariControlPhi φ ∧ IsCClassFunction G ∧
        Function.Commute S P ∧
        ∀ u v : Z,
          let R := c 0 * ‖S u - S v‖ + c 1 * ‖S u - P u‖ + c 2 * ‖S u - P v‖ +
            c 3 * ‖S v - P u‖ + c 4 * ‖S v - P v‖
          ψ ‖δ • (S u - S v) + (P u - P v)‖ ≤ G (ψ R) (φ R)) := by
  rfl

/-- Unfolding characterization of `IsEnrichedJungckHardyRogersCClassContraction δ c ψ φ G S P`. -/
@[grind =]
lemma isEnrichedJungckHardyRogersCClassContraction_iff {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {S P : Z → Z} :
    IsEnrichedJungckHardyRogersCClassContraction δ c ψ φ G S P ↔
      0 ≤ δ ∧ (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧
        IsAlteringDistance ψ ∧ IsAnsariControlPhi φ ∧ IsCClassFunction G ∧
        Function.Commute S P ∧
        ∀ u v : Z,
          let R := c 0 * ‖S u - S v‖ + c 1 * ‖S u - P u‖ + c 2 * ‖S u - P v‖ +
            c 3 * ‖S v - P u‖ + c 4 * ‖S v - P v‖
          ψ ‖δ • (S u - S v) + (P u - P v)‖ ≤ G (ψ R) (φ R) :=
  Iff.rfl

/-- The enrichment parameter $\delta$ of an enriched Jungck-type Hardy–Rogers $C$-class
contraction is nonnegative. -/
theorem IsEnrichedJungckHardyRogersCClassContraction.delta_nonneg {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {S P : Z → Z}
    (h : IsEnrichedJungckHardyRogersCClassContraction δ c ψ φ G S P) : 0 ≤ δ :=
  h.1

/-- Each weight $c_i$ of an enriched Jungck-type Hardy–Rogers $C$-class contraction is
nonnegative. -/
theorem IsEnrichedJungckHardyRogersCClassContraction.coeff_nonneg {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {S P : Z → Z}
    (h : IsEnrichedJungckHardyRogersCClassContraction δ c ψ φ G S P) (i : Fin 5) : 0 ≤ c i :=
  h.2.1 i

/-- The weights of an enriched Jungck-type Hardy–Rogers $C$-class contraction sum to $1$. -/
theorem IsEnrichedJungckHardyRogersCClassContraction.sum_coeff_eq_one {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {S P : Z → Z}
    (h : IsEnrichedJungckHardyRogersCClassContraction δ c ψ φ G S P) : ∑ i, c i = 1 :=
  h.2.2.1

/-- The gauge $\psi$ of an enriched Jungck-type Hardy–Rogers $C$-class contraction is an altering
distance function. -/
theorem IsEnrichedJungckHardyRogersCClassContraction.isAlteringDistance {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {S P : Z → Z}
    (h : IsEnrichedJungckHardyRogersCClassContraction δ c ψ φ G S P) : IsAlteringDistance ψ :=
  h.2.2.2.1

/-- The auxiliary control $\varphi$ of an enriched Jungck-type Hardy–Rogers $C$-class contraction
belongs to $\Phi_u$. -/
theorem IsEnrichedJungckHardyRogersCClassContraction.isAnsariControlPhi {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {S P : Z → Z}
    (h : IsEnrichedJungckHardyRogersCClassContraction δ c ψ φ G S P) : IsAnsariControlPhi φ :=
  h.2.2.2.2.1

/-- The control function $G$ of an enriched Jungck-type Hardy–Rogers $C$-class contraction is a
$C$-class function. -/
theorem IsEnrichedJungckHardyRogersCClassContraction.isCClassFunction {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {S P : Z → Z}
    (h : IsEnrichedJungckHardyRogersCClassContraction δ c ψ φ G S P) : IsCClassFunction G :=
  h.2.2.2.2.2.1

/-- The operators $S$ and $P$ of an enriched Jungck-type Hardy–Rogers $C$-class contraction
commute. -/
theorem IsEnrichedJungckHardyRogersCClassContraction.commute {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {S P : Z → Z}
    (h : IsEnrichedJungckHardyRogersCClassContraction δ c ψ φ G S P) : Function.Commute S P :=
  h.2.2.2.2.2.2.1

/-- The $C$-class contractive inequality of an enriched Jungck-type Hardy–Rogers $C$-class
contraction. -/
theorem IsEnrichedJungckHardyRogersCClassContraction.ineq {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {S P : Z → Z}
    (h : IsEnrichedJungckHardyRogersCClassContraction δ c ψ φ G S P) (u v : Z) :
    ψ ‖δ • (S u - S v) + (P u - P v)‖ ≤
      G (ψ (c 0 * ‖S u - S v‖ + c 1 * ‖S u - P u‖ + c 2 * ‖S u - P v‖ +
          c 3 * ‖S v - P u‖ + c 4 * ‖S v - P v‖))
        (φ (c 0 * ‖S u - S v‖ + c 1 * ‖S u - P u‖ + c 2 * ‖S u - P v‖ +
          c 3 * ‖S v - P u‖ + c 4 * ‖S v - P v‖)) :=
  h.2.2.2.2.2.2.2 u v

/-- Direct norm bound recovered from an enriched Jungck-type Hardy–Rogers $C$-class contraction via
`le_of_apply_le_of_isAlteringDistance`. -/
theorem IsEnrichedJungckHardyRogersCClassContraction.norm_le {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {S P : Z → Z}
    (h : IsEnrichedJungckHardyRogersCClassContraction δ c ψ φ G S P) (u v : Z) :
    ‖δ • (S u - S v) + (P u - P v)‖ ≤
      c 0 * ‖S u - S v‖ + c 1 * ‖S u - P u‖ + c 2 * ‖S u - P v‖ +
        c 3 * ‖S v - P u‖ + c 4 * ‖S v - P v‖ :=
  le_of_apply_le_of_isAlteringDistance h.isCClassFunction h.isAlteringDistance
    h.isAnsariControlPhi (norm_nonneg _)
    (sum5_nonneg h.coeff_nonneg (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _))
    (h.ineq u v)

end EnrichedJungckHardyRogersCClass

section Reductions

/-- Every enriched Hardy–Rogers contraction with positive total weight $L = \sum_i c_i > 0$
satisfies the $C$-class condition with normalized weights $c'_i = c_i / L$, $\psi = \varphi =
\mathrm{id}$, and $G(s, t) = L s$. -/
theorem IsEnrichedHardyRogersContraction.cClass_const_mul
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {δ : ℝ} {c : Fin 5 → ℝ} {P : Z → Z}
    (h : IsEnrichedHardyRogersContraction δ c P) (hsum : 0 < ∑ i, c i) :
    IsEnrichedHardyRogersCClassContraction δ (fun i ↦ c i / ∑ j, c j) id id
      (fun s _ ↦ (∑ j, c j) * s) P := by
  refine ⟨h.delta_nonneg, div_sum_nonneg h.coeff_nonneg hsum, sum_div_self_eq_one hsum,
    isAlteringDistance_id, isAnsariControlPhi_id, isCClassFunction_const_mul h.sum_coeff_lt_one,
    fun u v ↦ ?_⟩
  dsimp only [id_eq]
  rw [mul_sum5_div hsum]
  exact h.ineq u v

/-- Every enriched Hardy–Rogers contraction satisfies the $C$-class condition for suitable
normalized weights $c'$ and control triple $(\psi, \varphi, G)$. -/
theorem IsEnrichedHardyRogersContraction.exists_cClass
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {δ : ℝ} {c : Fin 5 → ℝ} {P : Z → Z}
    (h : IsEnrichedHardyRogersContraction δ c P) :
    ∃ (c' : Fin 5 → ℝ) (ψ φ : ℝ → ℝ) (G : ℝ → ℝ → ℝ),
      IsEnrichedHardyRogersCClassContraction δ c' ψ φ G P := by
  have hsum_nn : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ ↦ h.coeff_nonneg i
  rcases eq_or_lt_of_le hsum_nn with hzero | hpos
  · refine ⟨![1, 0, 0, 0, 0], id, id, fun _ _ ↦ 0, h.delta_nonneg, unitWeights_nonneg,
      unitWeights_sum, isAlteringDistance_id, isAnsariControlPhi_id,
      isCClassFunction_const_zero, fun u v ↦ ?_⟩
    dsimp only [id_eq]
    simpa [sum5_zero_of_sum_eq_zero h.coeff_nonneg hzero.symm] using h.ineq u v
  · exact ⟨_, _, _, _, h.cClass_const_mul hpos⟩

/-- Every enriched Jungck-type Hardy–Rogers contraction with positive total weight
$L = \sum_i c_i > 0$ satisfies the $C$-class condition with normalized weights $c'_i = c_i / L$,
$\psi = \varphi = \mathrm{id}$, and $G(s, t) = L s$. -/
theorem IsEnrichedJungckHardyRogersContraction.cClass_const_mul
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {δ : ℝ} {c : Fin 5 → ℝ} {S P : Z → Z}
    (h : IsEnrichedJungckHardyRogersContraction δ c S P) (hsum : 0 < ∑ i, c i) :
    IsEnrichedJungckHardyRogersCClassContraction δ (fun i ↦ c i / ∑ j, c j) id id
      (fun s _ ↦ (∑ j, c j) * s) S P := by
  refine ⟨h.delta_nonneg, div_sum_nonneg h.coeff_nonneg hsum, sum_div_self_eq_one hsum,
    isAlteringDistance_id, isAnsariControlPhi_id, isCClassFunction_const_mul h.sum_coeff_lt_one,
    h.commute, fun u v ↦ ?_⟩
  dsimp only [id_eq]
  rw [mul_sum5_div hsum]
  exact h.ineq u v

/-- Every enriched Jungck-type Hardy–Rogers contraction satisfies the $C$-class condition for
suitable normalized weights $c'$ and control triple $(\psi, \varphi, G)$. -/
theorem IsEnrichedJungckHardyRogersContraction.exists_cClass
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {δ : ℝ} {c : Fin 5 → ℝ} {S P : Z → Z}
    (h : IsEnrichedJungckHardyRogersContraction δ c S P) :
    ∃ (c' : Fin 5 → ℝ) (ψ φ : ℝ → ℝ) (G : ℝ → ℝ → ℝ),
      IsEnrichedJungckHardyRogersCClassContraction δ c' ψ φ G S P := by
  have hsum_nn : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ ↦ h.coeff_nonneg i
  rcases eq_or_lt_of_le hsum_nn with hzero | hpos
  · refine ⟨![1, 0, 0, 0, 0], id, id, fun _ _ ↦ 0, h.delta_nonneg, unitWeights_nonneg,
      unitWeights_sum, isAlteringDistance_id, isAnsariControlPhi_id,
      isCClassFunction_const_zero, h.commute, fun u v ↦ ?_⟩
    dsimp only [id_eq]
    simpa [sum5_zero_of_sum_eq_zero h.coeff_nonneg hzero.symm] using h.ineq u v
  · exact ⟨_, _, _, _, h.cClass_const_mul hpos⟩

end Reductions

section Examples

private lemma isAnsariControlPhi_half : IsAnsariControlPhi (fun t : ℝ ↦ t / 2) :=
  (isAnsariControlPhi_const_mul (by norm_num : (0 : ℝ) < 1 / 2)).congr fun t _ ↦ by ring

/-- Non-vacuity witness on $\mathbb{R}$: $P(x) = -x$ is an enriched Hardy–Rogers $C$-class
contraction with $\delta = 1$, $c = (1, 0, 0, 0, 0)$, $\psi(t) = t$, $\varphi(t) = t / 2$, and
$G(s, t) = s - t$. -/
theorem isEnrichedHardyRogersCClassContraction_neg :
    IsEnrichedHardyRogersCClassContraction 1 ![1, 0, 0, 0, 0] id (fun t ↦ t / 2)
      (fun s t ↦ s - t) (fun x : ℝ ↦ -x) := by
  refine ⟨zero_le_one, unitWeights_nonneg, unitWeights_sum, isAlteringDistance_id,
    isAnsariControlPhi_half, isCClassFunction_sub, fun u v ↦ ?_⟩
  dsimp only [id_eq]
  have hlhs : ‖(1 : ℝ) • (u - v) + (-u - -v)‖ = 0 := by
    rw [one_smul]
    have hzero : u - v + (-u - -v) = 0 := by ring
    rw [hzero, norm_zero]
  have hR : (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 0 * ‖u - v‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 1 * ‖u - -u‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 2 * ‖u - -v‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 3 * ‖v - -u‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 4 * ‖v - -v‖ = ‖u - v‖ := by
    norm_num
  rw [hlhs, hR]
  linarith [norm_nonneg (u - v)]

/-- Non-vacuity witness on $\mathbb{R}$: $S(x) = 3x$ and $P(x) = -x$ form an enriched Jungck-type
Hardy–Rogers $C$-class contraction with $\delta = 1/3$, $c = (1, 0, 0, 0, 0)$, $\psi(t) = t$,
$\varphi(t) = t / 2$, and $G(s, t) = s - t$. -/
theorem isEnrichedJungckHardyRogersCClassContraction_three_neg :
    IsEnrichedJungckHardyRogersCClassContraction (1 / 3) ![1, 0, 0, 0, 0] id (fun t ↦ t / 2)
      (fun s t ↦ s - t) (fun x : ℝ ↦ 3 * x) (fun x : ℝ ↦ -x) := by
  refine ⟨by norm_num, unitWeights_nonneg, unitWeights_sum, isAlteringDistance_id,
    isAnsariControlPhi_half, isCClassFunction_sub, fun x ↦ by ring, fun u v ↦ ?_⟩
  dsimp only [id_eq]
  have hlhs : ‖(1 / 3 : ℝ) • (3 * u - 3 * v) + (-u - -v)‖ = 0 := by
    rw [smul_eq_mul]
    have hzero : 1 / 3 * (3 * u - 3 * v) + (-u - -v) = 0 := by ring
    rw [hzero, norm_zero]
  have hR : (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 0 * ‖3 * u - 3 * v‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 1 * ‖3 * u - -u‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 2 * ‖3 * u - -v‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 3 * ‖3 * v - -u‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 4 * ‖3 * v - -v‖ = ‖3 * u - 3 * v‖ := by
    norm_num
  rw [hlhs, hR]
  linarith [norm_nonneg (3 * u - 3 * v)]

/-- Separation witness on $\mathbb{R}$: the fixed-point-free translation $P(x) = x + 1$ cannot be
an enriched Hardy–Rogers $C$-class contraction for any parameters
$(\delta, c, \psi, \varphi, G)$. -/
theorem not_exists_isEnrichedHardyRogersCClassContraction_add_one :
    ¬ ∃ δ c ψ φ G,
      IsEnrichedHardyRogersCClassContraction δ c ψ φ G (fun x : ℝ ↦ x + 1) := by
  rintro ⟨δ, c, ψ, φ, G, h⟩
  have hδ : 0 ≤ δ := h.delta_nonneg
  have hsum5 : c 0 + c 1 + c 2 + c 3 + c 4 = 1 := by
    simpa [Fin.sum_univ_five] using h.sum_coeff_eq_one
  have hcontra : ∀ {b : ℝ}, 0 ≤ b → b ≤ 1 →
      ψ (δ + 1) ≤ G (ψ b) (φ b) → False := fun {b} hb0 hb1 hle ↦ by
    have hpos : 0 ≤ δ + 1 := by linarith
    rcases eq_or_lt_of_le hb0 with rfl | hb_pos
    · have h0 := eq_zero_of_apply_le_zero_of_isAlteringDistance
        h.isCClassFunction h.isAlteringDistance h.isAnsariControlPhi hpos hle
      linarith
    · have hlt := lt_of_pos_of_apply_le_of_isAlteringDistance
        h.isCClassFunction h.isAlteringDistance h.isAnsariControlPhi hpos hb_pos hle
      linarith
  rcases le_total (c 3) (c 2) with h32 | h23
  · have hineq := h.ineq (1 : ℝ) 0
    have hlhs : ‖δ • ((1 : ℝ) - 0) + (((1 : ℝ) + 1) - (0 + 1))‖ = δ + 1 := by
      rw [smul_eq_mul, Real.norm_eq_abs]
      have heq : δ * (1 - 0) + ((1 + 1) - (0 + 1)) = δ + 1 := by ring
      rw [heq, abs_of_nonneg (by linarith)]
    have hR : c 0 * ‖(1 : ℝ) - 0‖ + c 1 * ‖(1 : ℝ) - (1 + 1)‖ + c 2 * ‖(1 : ℝ) - (0 + 1)‖ +
        c 3 * ‖(0 : ℝ) - (1 + 1)‖ + c 4 * ‖(0 : ℝ) - (0 + 1)‖ =
        c 0 + c 1 + 2 * c 3 + c 4 := by
      simp only [Real.norm_eq_abs]
      norm_num
      ring
    rw [hlhs, hR] at hineq
    have hnn : 0 ≤ c 0 + c 1 + 2 * c 3 + c 4 := by
      linarith [h.coeff_nonneg 0, h.coeff_nonneg 1, h.coeff_nonneg 3, h.coeff_nonneg 4]
    exact hcontra hnn (by linarith) hineq
  · have hineq := h.ineq (0 : ℝ) 1
    have hlhs : ‖δ • ((0 : ℝ) - 1) + (((0 : ℝ) + 1) - (1 + 1))‖ = δ + 1 := by
      rw [smul_eq_mul, Real.norm_eq_abs]
      have heq : δ * (0 - 1) + ((0 + 1) - (1 + 1)) = -(δ + 1) := by ring
      rw [heq, abs_neg, abs_of_nonneg (by linarith)]
    have hR : c 0 * ‖(0 : ℝ) - 1‖ + c 1 * ‖(0 : ℝ) - (0 + 1)‖ + c 2 * ‖(0 : ℝ) - (1 + 1)‖ +
        c 3 * ‖(1 : ℝ) - (0 + 1)‖ + c 4 * ‖(1 : ℝ) - (1 + 1)‖ =
        c 0 + c 1 + 2 * c 2 + c 4 := by
      simp only [Real.norm_eq_abs]
      norm_num
      ring
    rw [hlhs, hR] at hineq
    have hnn : 0 ≤ c 0 + c 1 + 2 * c 2 + c 4 := by
      linarith [h.coeff_nonneg 0, h.coeff_nonneg 1, h.coeff_nonneg 2, h.coeff_nonneg 4]
    exact hcontra hnn (by linarith) hineq

end Examples

end Papers.arxiv_2506_17806
