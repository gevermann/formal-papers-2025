module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chihiro Sato, Kouichi Takemura,
   "Degenerations of $q$-Heun equation", arXiv:2505.06857v1, https://arxiv.org/abs/2505.06857.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QDifference.ClassicalLimit
public import PaperLib.Analysis.QDifference.GaugeTransform
public import PaperLib.Analysis.QDifference.HeunODE
public import PaperLib.Analysis.QDifference.Quadratic

import Mathlib.Analysis.Real.Cardinality

/-!
# Core Definitions, $D_5^{(1)}$ Lax Reduction, and Confluent $q$-Heun Classes (`arXiv:2505.06857v1`)

Foundational definitions and introductory/structural results from Chihiro Sato and Kouichi Takemura,
*Degenerations of $q$-Heun equation* (`arXiv:2505.06857v1`, 2025-05-11;
`main.tex`, Sections 1, 2, and 5):

1. **Section 1 ($q\text{-P}(D_5^{(1)})$ and $q$-Heun reduction)**: parameter constraint
   $\kappa_1^2 \kappa_2^2 = q \prod_{i=1}^8 \nu_i$, the Jimbo--Sakai evolution equations, the
   scalar Lax operator $L_1$, its specialization $f = \nu_4$ to the repaired non-degenerate $q$-Heun
   equation, and the positive-real square-root identity $\nu_5^{1/2}\nu_6^{1/2}((\nu_6/\nu_5)^{1/2}
   + (\nu_6/\nu_5)^{-1/2}) = \nu_5 + \nu_6$.
2. **Section 2 (Hypergeometric reduction and Newton polygons)**: gauge transformation from
   $f(qx) - (\beta_1 x + \beta_0) f(x) + \gamma(1 - \tilde{\gamma}_1 x)(1 - \tilde{\gamma}_2 x)
   f(x/q) = 0$ to hypergeometric type and exact triangle/rectangle Newton polygons.
3. **Section 5 (Confluent, biconfluent, and doubly confluent $q$-Heun classes)**: coefficient
   conditions and reducedness predicates for all four confluent variants, six biconfluent variants,
   and four doubly confluent variants.
4. **Analytic multiplier and spiral-avoidance tools**: explicit meromorphic multipliers
   `scaledLinearShiftMultiplier` solving $u(qx) = (c_1 x - c_0) u(x)$ and non-emptiness /
   $q$-invariance of punctured domains avoiding discrete geometric spirals.

## Main declarations

* `qPD5ParameterConstraint`, `IsQPD5Evolution`, `d5LaxOp`, `d5LaxEq`,
  `isQuadQShiftEqOn_d5LaxEq_nu4_iff`, `isNonDegenQHeun_d5LaxEq_nu4`,
  `rpow_sqrt_pair_sum`, `cpow_sqrt_pair_sum_of_pos`.
* `isQuadQShiftEqOn_eqA0G20_qPochhammerInf_gauge_iff`,
  `quadNewtonPolygon_eqA0G20`, `quadNewtonPolygon_eqA10C10`.
* `IsConfluentQHeun1`, `IsConfluentQHeun2`, `IsConfluentQHeun3`, `IsConfluentQHeun4`.
* `IsBiconfluentQHeun1`, `IsBiconfluentQHeun2`, `IsBiconfluentQHeun3`,
  `IsBiconfluentQHeun4`, `IsBiconfluentQHeun5`, `IsBiconfluentQHeun6`.
* `IsDoublyConfluentQHeun1`, `IsDoublyConfluentQHeun2`,
  `IsDoublyConfluentQHeun3`, `IsDoublyConfluentQHeun4`.
* `scaledLinearShiftMultiplier`, `scaledLinearShiftMultiplier_mul_left`,
  `scaledLinearShiftMultiplier_ne_zero`, `spiralAvoidSet`,
  `exists_mem_spiralAvoidSet`, `exists_d5LaxEq_nonDegen_witness`.

## Source correspondence

* `main.tex` lines 78–325 and 1164–1442:
  - Eq. (1.7) (`\label{eq:qPD15}`): `qPD5ParameterConstraint`, `IsQPD5Evolution`.
  - Eq. (1.8) (`\label{eq:D5L1}`) and Eq. (1.9): `d5LaxOp`, `d5LaxEq`,
    `isQuadQShiftEqOn_d5LaxEq_nu4_iff`, `isNonDegenQHeun_d5LaxEq_nu4`.
  - `\label{prop:GT}`: `QCalculus.isQShiftEqOn_character_gauge`,
    `QCalculus.isQShiftEqOn_qPochhammerInf_gauge`, `QCalculus.isQShiftEqOn_thetaQ_gauge`.
  - Eqs. (`\label{eq:a0g20}`, `\label{eq:a10c10}`):
    `isQuadQShiftEqOn_eqA0G20_qPochhammerInf_gauge_iff`,
    `quadNewtonPolygon_eqA0G20`, `quadNewtonPolygon_eqA10C10`.
  - Eqs. (`\label{eq:cqHE}`–`\label{eq:dqHE4}`): confluent, biconfluent, and doubly confluent
    $q$-Heun predicates.

## Formalization notes

See `README.md#formalization-notes` for the Eq. (1.9) index correction, the Eq. (2.2)–(2.3)
gauge-direction adjustment ($g(x) = (q \tilde{\gamma}_1 x; q)_\infty f(x)$), and branch-cut notes
formalized alongside counterexamples in `ErrataWitnesses`.
-/

@[expose] public section

namespace Papers.arxiv_2505_06857

open QCalculus ODE

/-! ### Section 1: $q\text{-P}(D_5^{(1)})$ and Scalar Lax Reduction to $q$-Heun -/

section D5Lax

variable {K : Type*}

/-- Parameter constraint $\kappa_1^2 \kappa_2^2 = q \prod_{i=1}^8 \nu_i$ for
$q\text{-P}(D_5^{(1)})$ and its KNY descendants (`ν 0` through `ν 7` index
$\nu_1, \dots, \nu_8$). -/
def qPD5ParameterConstraint [CommSemiring K] (κ₁ κ₂ q : K) (ν : Fin 8 → K) : Prop :=
  κ₁ ^ 2 * κ₂ ^ 2 = q * ∏ i : Fin 8, ν i

theorem qPD5ParameterConstraint_def [CommSemiring K] (κ₁ κ₂ q : K) (ν : Fin 8 → K) :
    qPD5ParameterConstraint κ₁ κ₂ q ν = (κ₁ ^ 2 * κ₂ ^ 2 = q * ∏ i : Fin 8, ν i) :=
  rfl

@[simp, grind =]
theorem qPD5ParameterConstraint_iff [CommSemiring K] (κ₁ κ₂ q : K) (ν : Fin 8 → K) :
    qPD5ParameterConstraint κ₁ κ₂ q ν ↔ κ₁ ^ 2 * κ₂ ^ 2 = q * ∏ i : Fin 8, ν i :=
  Iff.rfl

/-- Jimbo--Sakai $q\text{-P}(D_5^{(1)})$ evolution equations (`eq:qPD15`) relating $(f, \bar{f})$
and $(g, \underline{g})$. -/
def IsQPD5Evolution [Field K] (ν : Fin 8 → K) (κ₁ κ₂ f fBar g gUnder : K) : Prop :=
  f * fBar =
      ν 2 * ν 3 * ((g - ν 4 / κ₂) * (g - ν 5 / κ₂)) / ((g - 1 / ν 0) * (g - 1 / ν 1)) ∧
    g * gUnder =
      (1 / (ν 0 * ν 1)) * ((f - κ₁ / ν 6) * (f - κ₁ / ν 7)) / ((f - ν 2) * (f - ν 3))

theorem isQPD5Evolution_def [Field K] (ν : Fin 8 → K) (κ₁ κ₂ f fBar g gUnder : K) :
    IsQPD5Evolution ν κ₁ κ₂ f fBar g gUnder =
      (f * fBar =
          ν 2 * ν 3 * ((g - ν 4 / κ₂) * (g - ν 5 / κ₂)) / ((g - 1 / ν 0) * (g - 1 / ν 1)) ∧
        g * gUnder =
          (1 / (ν 0 * ν 1)) * ((f - κ₁ / ν 6) * (f - κ₁ / ν 7)) / ((f - ν 2) * (f - ν 3))) :=
  rfl

@[simp, grind =]
theorem isQPD5Evolution_iff [Field K] (ν : Fin 8 → K) (κ₁ κ₂ f fBar g gUnder : K) :
    IsQPD5Evolution ν κ₁ κ₂ f fBar g gUnder ↔
      f * fBar =
          ν 2 * ν 3 * ((g - ν 4 / κ₂) * (g - ν 5 / κ₂)) / ((g - 1 / ν 0) * (g - 1 / ν 1)) ∧
        g * gUnder =
          (1 / (ν 0 * ν 1)) * ((f - κ₁ / ν 6) * (f - κ₁ / ν 7)) / ((f - ν 2) * (f - ν 3)) :=
  Iff.rfl

/-- KNY scalar Lax operator $L_1$ for $q\text{-P}(D_5^{(1)})$ (`eq:D5L1`) applied to `y` at
`z`. -/
def d5LaxOp [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (z : K) : K :=
  (z * (g * ν 0 - 1) * (g * ν 1 - 1) / (q * g) -
      ν 0 * ν 1 * ν 2 * ν 3 * (g - ν 4 / κ₂) * (g - ν 5 / κ₂) / (f * g)) * y z +
    ν 0 * ν 1 * (z - q * ν 2) * (z - q * ν 3) / (q * (q * f - z)) * (g * y z - y (z / q)) +
    (z - κ₁ / ν 6) * (z - κ₁ / ν 7) / (q * (f - z)) * (y z / g - y (q * z))

theorem d5LaxOp_def [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (z : K) :
    d5LaxOp ν κ₁ κ₂ q f g y z =
      (z * (g * ν 0 - 1) * (g * ν 1 - 1) / (q * g) -
          ν 0 * ν 1 * ν 2 * ν 3 * (g - ν 4 / κ₂) * (g - ν 5 / κ₂) / (f * g)) * y z +
        ν 0 * ν 1 * (z - q * ν 2) * (z - q * ν 3) / (q * (q * f - z)) * (g * y z - y (z / q)) +
        (z - κ₁ / ν 6) * (z - κ₁ / ν 7) / (q * (f - z)) * (y z / g - y (q * z)) :=
  rfl

/-- Solution predicate `L₁ y z = 0` for all `z ∈ S` on the $q\text{-P}(D_5^{(1)})$ Lax
operator. -/
def d5LaxEq [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (S : Set K) : Prop :=
  ∀ z ∈ S, d5LaxOp ν κ₁ κ₂ q f g y z = 0

theorem d5LaxEq_def [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (S : Set K) :
    d5LaxEq ν κ₁ κ₂ q f g y S = ∀ z ∈ S, d5LaxOp ν κ₁ κ₂ q f g y z = 0 :=
  rfl

@[simp, grind =]
theorem d5LaxEq_iff [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (S : Set K) :
    d5LaxEq ν κ₁ κ₂ q f g y S ↔ ∀ z ∈ S, d5LaxOp ν κ₁ κ₂ q f g y z = 0 :=
  Iff.rfl

/-- Repaired Eq. (1.9): substituting $f = \nu_4$ (`ν 3`) into the $D_5^{(1)}$ Lax equation
$L_1 y = 0$ is equivalent on $S \subseteq K \setminus \{\nu_4, q \nu_4\}$ to the quadratic
$q$-difference equation with $z y(z)$ coefficient carrying
$-(\nu_4 \nu_7 - \kappa_1)(\nu_4 \nu_8 - \kappa_1) / (\nu_1 \nu_2 \nu_4 \nu_7 \nu_8 g)$. -/
theorem isQuadQShiftEqOn_d5LaxEq_nu4_iff [Field K]
    {ν : Fin 8 → K} {κ₁ κ₂ q g : K} (hcon : qPD5ParameterConstraint κ₁ κ₂ q ν)
    (hν : ∀ i, ν i ≠ 0) (hκ₂ : κ₂ ≠ 0) (hq : q ≠ 0) (hg : g ≠ 0)
    {y : K → K} {S : Set K} (hS : ∀ z ∈ S, z ≠ ν 3 ∧ z ≠ q * ν 3) :
    d5LaxEq ν κ₁ κ₂ q (ν 3) g y S ↔
      IsQuadQShiftEqOn
        (1 / (ν 0 * ν 1))
        (-((κ₁ / ν 6 + κ₁ / ν 7) / (ν 0 * ν 1)))
        (κ₁ ^ 2 / (ν 0 * ν 1 * ν 6 * ν 7))
        (1 / ν 0 + 1 / ν 1)
        ((ν 3 * ν 6 - κ₁) * (ν 3 * ν 7 - κ₁) / (ν 0 * ν 1 * ν 3 * ν 6 * ν 7 * g) -
          (ν 3 / ν 0 + ν 3 / ν 1 + q * ν 2 * ν 4 / κ₂ + q * ν 2 * ν 5 / κ₂))
        (q * ν 2 * ν 3 * (ν 4 + ν 5) / κ₂)
        1
        (-(q * ν 2 + ν 3))
        (q * ν 2 * ν 3)
        q y S := by
  have hprod : κ₁ ^ 2 * κ₂ ^ 2 =
      q * (ν 0 * ν 1 * ν 2 * ν 3 * ν 4 * ν 5 * ν 6 * ν 7) := by
    rw [qPD5ParameterConstraint_def, Fin.prod_univ_eight] at hcon
    simpa only [mul_assoc] using hcon
  have hν0 : ν 0 ≠ 0 := hν 0
  have hν1 : ν 1 ≠ 0 := hν 1
  have hν3 : ν 3 ≠ 0 := hν 3
  have hν4 : ν 4 ≠ 0 := hν 4
  have hν5 : ν 5 ≠ 0 := hν 5
  have hν6 : ν 6 ≠ 0 := hν 6
  have hν7 : ν 7 ≠ 0 := hν 7
  rw [d5LaxEq_iff, isQuadQShiftEqOn_iff]
  refine forall₂_congr fun z hz ↦ ?_
  obtain ⟨hz3, hzq3⟩ := hS z hz
  have hzf : ν 3 - z ≠ 0 := sub_ne_zero.mpr hz3.symm
  have hzqf : q * ν 3 - z ≠ 0 := sub_ne_zero.mpr hzq3.symm
  have hfac : q * (z - ν 3) / (ν 0 * ν 1) ≠ 0 :=
    div_ne_zero (mul_ne_zero hq (sub_ne_zero.mpr hz3)) (mul_ne_zero hν0 hν1)
  have hid :
      q * (z - ν 3) / (ν 0 * ν 1) * d5LaxOp ν κ₁ κ₂ q (ν 3) g y z =
        (1 / (ν 0 * ν 1) * z ^ 2 +
            -((κ₁ / ν 6 + κ₁ / ν 7) / (ν 0 * ν 1)) * z +
            κ₁ ^ 2 / (ν 0 * ν 1 * ν 6 * ν 7)) * y (q * z) -
          ((1 / ν 0 + 1 / ν 1) * z ^ 2 +
            ((ν 3 * ν 6 - κ₁) * (ν 3 * ν 7 - κ₁) / (ν 0 * ν 1 * ν 3 * ν 6 * ν 7 * g) -
              (ν 3 / ν 0 + ν 3 / ν 1 + q * ν 2 * ν 4 / κ₂ + q * ν 2 * ν 5 / κ₂)) * z +
            q * ν 2 * ν 3 * (ν 4 + ν 5) / κ₂) * y z +
          (1 * z ^ 2 + -(q * ν 2 + ν 3) * z + q * ν 2 * ν 3) * y (z / q) := by
    rw [d5LaxOp_def]
    field_simp [hν0, hν1, hν3, hν4, hν5, hν6, hν7, hκ₂, hq, hg, hzf, hzqf]
    linear_combination (z - ν 3) ^ 2 * (z - q * ν 3) * y z * hprod
  constructor
  · intro h
    rw [← hid, h, mul_zero]
  · intro h
    have hmul : q * (z - ν 3) / (ν 0 * ν 1) * d5LaxOp ν κ₁ κ₂ q (ν 3) g y z = 0 := by
      rw [hid]; exact h
    exact (mul_eq_zero.mp hmul).resolve_left hfac

/-- Under nonzero parameters, the $f = \nu_4$ specialization of $D_5^{(1)}$ satisfies the
non-degenerate $q$-Heun condition $\alpha_2 \alpha_0 \gamma_2 \gamma_0 \neq 0$. -/
theorem isNonDegenQHeun_d5LaxEq_nu4 [Field K]
    {ν : Fin 8 → K} {κ₁ q : K}
    (hν0 : ν 0 ≠ 0) (hν1 : ν 1 ≠ 0) (hν2 : ν 2 ≠ 0) (hν3 : ν 3 ≠ 0)
    (hν6 : ν 6 ≠ 0) (hν7 : ν 7 ≠ 0) (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0) :
    IsNonDegenQHeun
      (1 / (ν 0 * ν 1))
      (κ₁ ^ 2 / (ν 0 * ν 1 * ν 6 * ν 7))
      (1 : K)
      (q * ν 2 * ν 3) := by
  rw [isNonDegenQHeun_iff_ne_zero]
  refine ⟨div_ne_zero one_ne_zero (mul_ne_zero hν0 hν1), ?_, one_ne_zero, ?_⟩
  · exact div_ne_zero (pow_ne_zero 2 hκ₁)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hν0 hν1) hν6) hν7)
  · exact mul_ne_zero (mul_ne_zero hq hν2) hν3

/-- Positive-real square-root identity from Eq. (1.9):
$\nu_5^{1/2} \nu_6^{1/2} \bigl((\nu_6 / \nu_5)^{1/2} + (\nu_6 / \nu_5)^{-1/2}\bigr) = \nu_5 + \nu_6$
for $\nu_5 > 0$ and $\nu_6 > 0$ in `ℝ`. -/
theorem rpow_sqrt_pair_sum {ν₅ ν₆ : ℝ} (h₅ : 0 < ν₅) (h₆ : 0 < ν₆) :
    ν₅ ^ (1 / 2 : ℝ) * ν₆ ^ (1 / 2 : ℝ) *
        ((ν₆ / ν₅) ^ (1 / 2 : ℝ) + (ν₆ / ν₅) ^ (-(1 / 2 : ℝ))) = ν₅ + ν₆ := by
  have hdiv : (ν₆ / ν₅) ^ (1 / 2 : ℝ) = ν₆ ^ (1 / 2 : ℝ) / ν₅ ^ (1 / 2 : ℝ) :=
    Real.div_rpow h₆.le h₅.le (1 / 2)
  have hneg : (ν₆ / ν₅) ^ (-(1 / 2 : ℝ)) = ν₅ ^ (1 / 2 : ℝ) / ν₆ ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_neg (div_nonneg h₆.le h₅.le), hdiv, inv_div]
  have h5_ne : ν₅ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h₅ _).ne'
  have h6_ne : ν₆ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h₆ _).ne'
  have h5_sq : ν₅ ^ (1 / 2 : ℝ) * ν₅ ^ (1 / 2 : ℝ) = ν₅ := by
    rw [← Real.rpow_add h₅]; norm_num
  have h6_sq : ν₆ ^ (1 / 2 : ℝ) * ν₆ ^ (1 / 2 : ℝ) = ν₆ := by
    rw [← Real.rpow_add h₆]; norm_num
  rw [hdiv, hneg]
  field_simp [h5_ne, h6_ne]
  nlinarith [h5_sq, h6_sq]

/-- Complex positive-real specialization of `rpow_sqrt_pair_sum`. -/
theorem cpow_sqrt_pair_sum_of_pos {ν₅ ν₆ : ℝ} (h₅ : 0 < ν₅) (h₆ : 0 < ν₆) :
    (ν₅ : ℂ) ^ (1 / 2 : ℂ) * (ν₆ : ℂ) ^ (1 / 2 : ℂ) *
        (((ν₆ : ℂ) / (ν₅ : ℂ)) ^ (1 / 2 : ℂ) + ((ν₆ : ℂ) / (ν₅ : ℂ)) ^ (-(1 / 2 : ℂ))) =
      (ν₅ : ℂ) + (ν₆ : ℂ) := by
  have hR := congr_arg (fun r : ℝ ↦ (r : ℂ)) (rpow_sqrt_pair_sum h₅ h₆)
  push_cast at hR
  have h₅' : (0 : ℝ) ≤ ν₅ := h₅.le
  have h₆' : (0 : ℝ) ≤ ν₆ := h₆.le
  have hdiv : 0 ≤ ν₆ / ν₅ := div_nonneg h₆' h₅'
  have hhalf : (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by norm_num
  have hneg : (((-(1 / 2 : ℝ) : ℝ) : ℂ)) = -(1 / 2 : ℂ) := by norm_num
  rw [Complex.ofReal_cpow h₅', Complex.ofReal_cpow h₆',
    Complex.ofReal_cpow hdiv, Complex.ofReal_cpow hdiv] at hR
  simpa only [Complex.ofReal_div, hhalf, hneg] using hR

end D5Lax

/-! ### Section 2: Hypergeometric Reduction (`eq:a0g20` → `eq:a10c10`) and Newton Polygons -/

section Section2

/-- Repaired gauge reduction of Eq. (2.2) (`eq:a0g20`): applying $g(x) =
(q \tilde{\gamma}_1 x; q)_\infty f(x)$ (equivalently $f(x) = g(x)/(q\tilde{\gamma}_1 x; q)_\infty$)
transforms $f(qx) - (\beta_1 x + \beta_0) f(x) + \gamma(1 - \tilde{\gamma}_1 x)
(1 - \tilde{\gamma}_2 x) f(x/q) = 0$ into Eq. (2.3) (`eq:a10c10`) of hypergeometric type. -/
theorem isQuadQShiftEqOn_eqA0G20_qPochhammerInf_gauge_iff
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {β₁ β₀ γ γ₁' γ₂' q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {f : 𝕜 → 𝕜} {S : Set 𝕜}
    (hne : ∀ x ∈ S, TauCeti.qPochhammerInf (q * γ₁' * x) q ≠ 0) :
    (IsQuadQShiftEqOn 0 (-q * γ₁') 1 0 β₁ β₀ 0 (-γ * γ₂') γ q
        (fun x ↦ TauCeti.qPochhammerInf (q * γ₁' * x) q * f x) S ↔
      IsQuadQShiftEqOn 0 0 1 0 β₁ β₀ (γ * γ₁' * γ₂') (-γ * (γ₁' + γ₂')) γ q f S) ∧
      IsHypergeomQDiff (0 : 𝕜) (0 : 𝕜) (0 : 𝕜) := by
  refine ⟨?_, ⟨rfl, rfl, rfl⟩⟩
  have hiff := isQuadQShiftEqOn_qPochhammerInf_gauge_iff
    (α₁ := (0 : 𝕜)) (α₀ := (1 : 𝕜)) (β₂ := (0 : 𝕜)) (β₁ := β₁) (β₀ := β₀)
    (γ₁ := -γ * γ₂') (γ₀ := γ) (r := γ₁') (q := q) hq0 hq1 (y := f) (S := S) hne
  constructor
  · intro h
    have h1 : IsQuadQShiftEqOn (-q * γ₁' * 0) (0 - q * γ₁' * 1) 1 0 β₁ β₀ 0 (-γ * γ₂') γ q
        (fun x ↦ TauCeti.qPochhammerInf (q * γ₁' * x) q * f x) S :=
      h.congr_coeffs (by ring) (by ring) rfl rfl rfl rfl rfl rfl rfl
    exact (hiff.mp h1).congr_coeffs rfl rfl rfl rfl rfl rfl (by ring) (by ring) rfl
  · intro h
    have h1 : IsQuadQShiftEqOn 0 0 1 0 β₁ β₀ (-γ₁' * (-γ * γ₂')) (-γ * γ₂' - γ₁' * γ) γ q
        f S :=
      h.congr_coeffs rfl rfl rfl rfl rfl rfl (by ring) (by ring) rfl
    exact (hiff.mpr h1).congr_coeffs (by ring) (by ring) rfl rfl rfl rfl rfl rfl rfl

/-- Newton polygon of Eq. (2.2) (`eq:a0g20`) when $\gamma \tilde{\gamma}_1 \tilde{\gamma}_2
\neq 0$: equals the triangle $\mathrm{conv}\{(-1, 2), (-1, 0), (1, 0)\}$. -/
theorem quadNewtonPolygon_eqA0G20 {R : Type*} [CommRing R] [IsDomain R]
    {β₁ β₀ γ γ₁' γ₂' : R} (hγ : γ ≠ 0) (hγ₁ : γ₁' ≠ 0) (hγ₂ : γ₂' ≠ 0) :
    quadNewtonPolygon (0 : R) 0 1 0 β₁ β₀ (γ * γ₁' * γ₂') (-γ * (γ₁' + γ₂')) γ =
      convexHull ℝ ({(-1, 2), (-1, 0), (1, 0)} : Set (ℝ × ℝ)) := by
  let V : Set (ℝ × ℝ) := {(-1, 2), (-1, 0), (1, 0)}
  have hV_sub : V ⊆ (fun p : ℤ × ℤ ↦ ((p.1 : ℝ), (p.2 : ℝ))) ''
      (quadNewtonSupport (0 : R) 0 1 0 β₁ β₀ (γ * γ₁' * γ₂') (-γ * (γ₁' + γ₂')) γ :
        Set (ℤ × ℤ)) := by
    rintro p (rfl | rfl | rfl)
    · refine ⟨(-1, 2), (mem_quadNewtonSupport_iff ..).mpr
        ⟨Or.inl rfl, Or.inr (Or.inr rfl), ?_⟩, by simp⟩
      simpa using mul_ne_zero (mul_ne_zero hγ hγ₁) hγ₂
    · exact ⟨(-1, 0), (mem_quadNewtonSupport_iff ..).mpr ⟨Or.inl rfl, Or.inl rfl, hγ⟩,
        by simp⟩
    · exact ⟨(1, 0), (mem_quadNewtonSupport_iff ..).mpr
        ⟨Or.inr (Or.inr rfl), Or.inl rfl, by simp⟩, by simp⟩
  refine quadNewtonPolygon_eq_convexHull_of_subset hV_sub fun ⟨i, j⟩ hp ↦ ?_
  obtain ⟨hi, hj, hne⟩ := (mem_quadNewtonSupport_iff ..).mp hp
  have h12 : ((-1 : ℝ), (2 : ℝ)) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
  have h10 : ((-1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
  have h30 : ((1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
  have hconv : Convex ℝ (convexHull ℝ V) := convex_convexHull ℝ V
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    simp only [quadCoeffAt_one_two, quadCoeffAt_one_one, quadCoeffAt_one_zero,
      quadCoeffAt_zero_two, quadCoeffAt_zero_one, quadCoeffAt_zero_zero,
      quadCoeffAt_neg_one_two, quadCoeffAt_neg_one_one, quadCoeffAt_neg_one_zero,
      ne_eq, not_true_eq_false] at hne
  · push_cast; exact h10
  · push_cast
    convert hconv h10 h12 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) using 1
    ext <;> norm_num
  · push_cast; exact h12
  · push_cast
    convert hconv h10 h30 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) using 1
    ext <;> norm_num
  · push_cast
    convert hconv h12 h30 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) using 1
    ext <;> norm_num
  · push_cast; exact h30

/-- Newton polygon of Eq. (2.3) (`eq:a10c10`) when $q \gamma \tilde{\gamma}_1 \tilde{\gamma}_2
\neq 0$: equals the hypergeometric rectangle $[-1, 1] \times [0, 1]$. -/
theorem quadNewtonPolygon_eqA10C10 {R : Type*} [CommRing R] [IsDomain R]
    {β₁ β₀ γ γ₁' γ₂' q : R} (hq : q ≠ 0) (hγ : γ ≠ 0) (hγ₁ : γ₁' ≠ 0) (hγ₂ : γ₂' ≠ 0) :
    quadNewtonPolygon (0 : R) (-q * γ₁') 1 0 β₁ β₀ 0 (-γ * γ₂') γ =
        convexHull ℝ ({(-1, 0), (-1, 1), (1, 0), (1, 1)} : Set (ℝ × ℝ)) ∧
      quadNewtonPolygon (0 : R) (-q * γ₁') 1 0 β₁ β₀ 0 (-γ * γ₂') γ =
        Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  let V : Set (ℝ × ℝ) := {(-1, 0), (-1, 1), (1, 0), (1, 1)}
  have hV_sub : V ⊆ (fun p : ℤ × ℤ ↦ ((p.1 : ℝ), (p.2 : ℝ))) ''
      (quadNewtonSupport (0 : R) (-q * γ₁') 1 0 β₁ β₀ 0 (-γ * γ₂') γ : Set (ℤ × ℤ)) := by
    rintro p (rfl | rfl | rfl | rfl)
    · exact ⟨(-1, 0), (mem_quadNewtonSupport_iff ..).mpr ⟨Or.inl rfl, Or.inl rfl, hγ⟩,
        by simp⟩
    · refine ⟨(-1, 1), (mem_quadNewtonSupport_iff ..).mpr
        ⟨Or.inl rfl, Or.inr (Or.inl rfl), ?_⟩, by simp⟩
      simpa using mul_ne_zero (neg_ne_zero.mpr hγ) hγ₂
    · exact ⟨(1, 0), (mem_quadNewtonSupport_iff ..).mpr
        ⟨Or.inr (Or.inr rfl), Or.inl rfl, by simp⟩, by simp⟩
    · refine ⟨(1, 1), (mem_quadNewtonSupport_iff ..).mpr
        ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), ?_⟩, by simp⟩
      simpa using mul_ne_zero (neg_ne_zero.mpr hq) hγ₁
  have hHull : quadNewtonPolygon (0 : R) (-q * γ₁') 1 0 β₁ β₀ 0 (-γ * γ₂') γ =
      convexHull ℝ V := by
    refine quadNewtonPolygon_eq_convexHull_of_subset hV_sub fun ⟨i, j⟩ hp ↦ ?_
    obtain ⟨hi, hj, hne⟩ := (mem_quadNewtonSupport_iff ..).mp hp
    have h10 : ((-1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have h11 : ((-1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have h30 : ((1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have h31 : ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hconv : Convex ℝ (convexHull ℝ V) := convex_convexHull ℝ V
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      simp only [quadCoeffAt_one_two, quadCoeffAt_one_one, quadCoeffAt_one_zero,
        quadCoeffAt_zero_two, quadCoeffAt_zero_one, quadCoeffAt_zero_zero,
        quadCoeffAt_neg_one_two, quadCoeffAt_neg_one_one, quadCoeffAt_neg_one_zero,
        ne_eq, not_true_eq_false] at hne
    · push_cast; exact h10
    · push_cast; exact h11
    · push_cast
      convert hconv h10 h30 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) using 1
      ext <;> norm_num
    · push_cast
      convert hconv h11 h31 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) using 1
      ext <;> norm_num
    · push_cast; exact h30
    · push_cast; exact h31
  refine ⟨hHull, ?_⟩
  rw [hHull]
  refine Set.Subset.antisymm ?_ ?_
  · refine convexHull_min ?_ ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1))
    rintro p (rfl | rfl | rfl | rfl) <;> simp
  · rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have h10 : ((-1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have h11 : ((-1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have h30 : ((1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have h31 : ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hconv : Convex ℝ (convexHull ℝ V) := convex_convexHull ℝ V
    have hbot : (x, (0 : ℝ)) ∈ convexHull ℝ V := by
      have ha : 0 ≤ (1 - x) / 2 := by linarith
      have hb : 0 ≤ (1 + x) / 2 := by linarith
      convert hconv h10 h30 ha hb (by ring) using 1
      ext <;> dsimp <;> ring
    have htop : (x, (1 : ℝ)) ∈ convexHull ℝ V := by
      have ha : 0 ≤ (1 - x) / 2 := by linarith
      have hb : 0 ≤ (1 + x) / 2 := by linarith
      convert hconv h11 h31 ha hb (by ring) using 1
      ext <;> dsimp <;> ring
    have hy0 : 0 ≤ 1 - y := by linarith
    convert hconv hbot htop hy0 hy1 (by ring) using 1
    ext <;> dsimp <;> ring

end Section2

/-! ### Section 5: Canonical Confluent, Biconfluent, and Doubly Confluent $q$-Heun Classes -/

section ClassificationPredicates

variable {R : Type*}

/-- Canonical confluent $q$-Heun condition (`eq:cqHE`): $\alpha_2 = 0$ and
$\alpha_1 \alpha_0 \gamma_2 \gamma_0 \neq 0$. -/
def IsConfluentQHeun1 [Mul R] [Zero R] (α₂ α₁ α₀ γ₂ γ₀ : R) : Prop :=
  α₂ = 0 ∧ α₁ * α₀ * γ₂ * γ₀ ≠ 0

/-- Second confluent $q$-Heun variant (`eq:cqHE2`): $\gamma_2 = 0$ and
$\alpha_2 \alpha_0 \gamma_1 \gamma_0 \neq 0$. -/
def IsConfluentQHeun2 [Mul R] [Zero R] (α₂ α₀ γ₂ γ₁ γ₀ : R) : Prop :=
  γ₂ = 0 ∧ α₂ * α₀ * γ₁ * γ₀ ≠ 0

/-- Third confluent $q$-Heun variant (`eq:cqHE3`): $\gamma_0 = 0$ and
$\alpha_2 \alpha_0 \gamma_2 \gamma_1 \neq 0$. -/
def IsConfluentQHeun3 [Mul R] [Zero R] (α₂ α₀ γ₂ γ₁ γ₀ : R) : Prop :=
  γ₀ = 0 ∧ α₂ * α₀ * γ₂ * γ₁ ≠ 0

/-- Fourth confluent $q$-Heun variant (`eq:cqHE4`): $\alpha_0 = 0$ and
$\alpha_2 \alpha_1 \gamma_2 \gamma_0 \neq 0$. -/
def IsConfluentQHeun4 [Mul R] [Zero R] (α₂ α₁ α₀ γ₂ γ₀ : R) : Prop :=
  α₀ = 0 ∧ α₂ * α₁ * γ₂ * γ₀ ≠ 0

@[simp, grind =] theorem isConfluentQHeun1_iff [Mul R] [Zero R] (α₂ α₁ α₀ γ₂ γ₀ : R) :
    IsConfluentQHeun1 α₂ α₁ α₀ γ₂ γ₀ ↔ α₂ = 0 ∧ α₁ * α₀ * γ₂ * γ₀ ≠ 0 := Iff.rfl

@[simp, grind =] theorem isConfluentQHeun2_iff [Mul R] [Zero R] (α₂ α₀ γ₂ γ₁ γ₀ : R) :
    IsConfluentQHeun2 α₂ α₀ γ₂ γ₁ γ₀ ↔ γ₂ = 0 ∧ α₂ * α₀ * γ₁ * γ₀ ≠ 0 := Iff.rfl

@[simp, grind =] theorem isConfluentQHeun3_iff [Mul R] [Zero R] (α₂ α₀ γ₂ γ₁ γ₀ : R) :
    IsConfluentQHeun3 α₂ α₀ γ₂ γ₁ γ₀ ↔ γ₀ = 0 ∧ α₂ * α₀ * γ₂ * γ₁ ≠ 0 := Iff.rfl

@[simp, grind =] theorem isConfluentQHeun4_iff [Mul R] [Zero R] (α₂ α₁ α₀ γ₂ γ₀ : R) :
    IsConfluentQHeun4 α₂ α₁ α₀ γ₂ γ₀ ↔ α₀ = 0 ∧ α₂ * α₁ * γ₂ * γ₀ ≠ 0 := Iff.rfl

/-- Canonical biconfluent $q$-Heun condition (`eq:bqHE`): $\alpha_2 = \alpha_1 = 0$, $\alpha_0 = 1$,
and $\beta_2 \gamma_2 \gamma_0 \neq 0$. -/
def IsBiconfluentQHeun1 [Mul R] [Zero R] [One R] (α₂ α₁ α₀ β₂ γ₂ γ₀ : R) : Prop :=
  α₂ = 0 ∧ α₁ = 0 ∧ α₀ = 1 ∧ β₂ * γ₂ * γ₀ ≠ 0

/-- Second biconfluent $q$-Heun variant (`eq:bqHE2`): $\gamma_2 = \gamma_1 = 0$, $\gamma_0 = 1$,
and $\alpha_2 \alpha_0 \beta_2 \neq 0$. -/
def IsBiconfluentQHeun2 [Mul R] [Zero R] [One R] (α₂ α₀ β₂ γ₂ γ₁ γ₀ : R) : Prop :=
  γ₂ = 0 ∧ γ₁ = 0 ∧ γ₀ = 1 ∧ α₂ * α₀ * β₂ ≠ 0

/-- Third biconfluent $q$-Heun variant (`eq:bqHE3`): $\gamma_2 = 1$, $\gamma_1 = \gamma_0 = 0$,
and $\alpha_2 \alpha_0 \beta_0 \neq 0$. -/
def IsBiconfluentQHeun3 [Mul R] [Zero R] [One R] (α₂ α₀ β₀ γ₂ γ₁ γ₀ : R) : Prop :=
  γ₂ = 1 ∧ γ₁ = 0 ∧ γ₀ = 0 ∧ α₂ * α₀ * β₀ ≠ 0

/-- Fourth biconfluent $q$-Heun variant (`eq:bqHE4`): $\alpha_2 = 1$, $\alpha_1 = \alpha_0 = 0$,
and $\beta_0 \gamma_2 \gamma_0 \neq 0$. -/
def IsBiconfluentQHeun4 [Mul R] [Zero R] [One R] (α₂ α₁ α₀ β₀ γ₂ γ₀ : R) : Prop :=
  α₂ = 1 ∧ α₁ = 0 ∧ α₀ = 0 ∧ β₀ * γ₂ * γ₀ ≠ 0

/-- Fifth biconfluent $q$-Heun variant (`eq:bqHE5`): $\alpha_2 = \gamma_2 = 0$ and
$\alpha_1 \alpha_0 \beta_2 \gamma_1 \gamma_0 \neq 0$. -/
def IsBiconfluentQHeun5 [Mul R] [Zero R] (α₂ α₁ α₀ β₂ γ₂ γ₁ γ₀ : R) : Prop :=
  α₂ = 0 ∧ γ₂ = 0 ∧ α₁ * α₀ * β₂ * γ₁ * γ₀ ≠ 0

/-- Sixth biconfluent $q$-Heun variant (`eq:bqHE6`): $\alpha_0 = \gamma_0 = 0$ and
$\alpha_2 \alpha_1 \beta_0 \gamma_2 \gamma_1 \neq 0$. -/
def IsBiconfluentQHeun6 [Mul R] [Zero R] (α₂ α₁ α₀ β₀ γ₂ γ₁ γ₀ : R) : Prop :=
  α₀ = 0 ∧ γ₀ = 0 ∧ α₂ * α₁ * β₀ * γ₂ * γ₁ ≠ 0

@[simp, grind =] theorem isBiconfluentQHeun1_iff [Mul R] [Zero R] [One R]
    (α₂ α₁ α₀ β₂ γ₂ γ₀ : R) :
    IsBiconfluentQHeun1 α₂ α₁ α₀ β₂ γ₂ γ₀ ↔ α₂ = 0 ∧ α₁ = 0 ∧ α₀ = 1 ∧ β₂ * γ₂ * γ₀ ≠ 0 :=
  Iff.rfl

@[simp, grind =] theorem isBiconfluentQHeun2_iff [Mul R] [Zero R] [One R]
    (α₂ α₀ β₂ γ₂ γ₁ γ₀ : R) :
    IsBiconfluentQHeun2 α₂ α₀ β₂ γ₂ γ₁ γ₀ ↔ γ₂ = 0 ∧ γ₁ = 0 ∧ γ₀ = 1 ∧ α₂ * α₀ * β₂ ≠ 0 :=
  Iff.rfl

@[simp, grind =] theorem isBiconfluentQHeun3_iff [Mul R] [Zero R] [One R]
    (α₂ α₀ β₀ γ₂ γ₁ γ₀ : R) :
    IsBiconfluentQHeun3 α₂ α₀ β₀ γ₂ γ₁ γ₀ ↔ γ₂ = 1 ∧ γ₁ = 0 ∧ γ₀ = 0 ∧ α₂ * α₀ * β₀ ≠ 0 :=
  Iff.rfl

@[simp, grind =] theorem isBiconfluentQHeun4_iff [Mul R] [Zero R] [One R]
    (α₂ α₁ α₀ β₀ γ₂ γ₀ : R) :
    IsBiconfluentQHeun4 α₂ α₁ α₀ β₀ γ₂ γ₀ ↔ α₂ = 1 ∧ α₁ = 0 ∧ α₀ = 0 ∧ β₀ * γ₂ * γ₀ ≠ 0 :=
  Iff.rfl

@[simp, grind =] theorem isBiconfluentQHeun5_iff [Mul R] [Zero R]
    (α₂ α₁ α₀ β₂ γ₂ γ₁ γ₀ : R) :
    IsBiconfluentQHeun5 α₂ α₁ α₀ β₂ γ₂ γ₁ γ₀ ↔ α₂ = 0 ∧ γ₂ = 0 ∧ α₁ * α₀ * β₂ * γ₁ * γ₀ ≠ 0 :=
  Iff.rfl

@[simp, grind =] theorem isBiconfluentQHeun6_iff [Mul R] [Zero R]
    (α₂ α₁ α₀ β₀ γ₂ γ₁ γ₀ : R) :
    IsBiconfluentQHeun6 α₂ α₁ α₀ β₀ γ₂ γ₁ γ₀ ↔ α₀ = 0 ∧ γ₀ = 0 ∧ α₂ * α₁ * β₀ * γ₂ * γ₁ ≠ 0 :=
  Iff.rfl

/-- Canonical doubly confluent $q$-Heun condition (`eq:dqHE`): $\alpha_2 = \alpha_0 = 0$,
$\alpha_1 = 1$, and $\gamma_2 \gamma_0 \neq 0$. -/
def IsDoublyConfluentQHeun1 [Mul R] [Zero R] [One R] (α₂ α₁ α₀ γ₂ γ₀ : R) : Prop :=
  α₂ = 0 ∧ α₁ = 1 ∧ α₀ = 0 ∧ γ₂ * γ₀ ≠ 0

/-- Second doubly confluent $q$-Heun variant (`eq:dqHE2`): $\gamma_2 = \gamma_0 = 0$,
$\gamma_1 = 1$, and $\alpha_2 \alpha_0 \neq 0$. -/
def IsDoublyConfluentQHeun2 [Mul R] [Zero R] [One R] (α₂ α₀ γ₂ γ₁ γ₀ : R) : Prop :=
  γ₂ = 0 ∧ γ₁ = 1 ∧ γ₀ = 0 ∧ α₂ * α₀ ≠ 0

/-- Third doubly confluent $q$-Heun variant (`eq:dqHE3`): $\alpha_2 = \gamma_0 = 0$ and
$\alpha_1 \alpha_0 \gamma_2 \gamma_1 \neq 0$. -/
def IsDoublyConfluentQHeun3 [Mul R] [Zero R] (α₂ α₁ α₀ γ₂ γ₁ γ₀ : R) : Prop :=
  α₂ = 0 ∧ γ₀ = 0 ∧ α₁ * α₀ * γ₂ * γ₁ ≠ 0

/-- Fourth doubly confluent $q$-Heun variant (`eq:dqHE4`): $\alpha_0 = \gamma_2 = 0$ and
$\alpha_2 \alpha_1 \gamma_1 \gamma_0 \neq 0$. -/
def IsDoublyConfluentQHeun4 [Mul R] [Zero R] (α₂ α₁ α₀ γ₂ γ₁ γ₀ : R) : Prop :=
  α₀ = 0 ∧ γ₂ = 0 ∧ α₂ * α₁ * γ₁ * γ₀ ≠ 0

@[simp, grind =] theorem isDoublyConfluentQHeun1_iff [Mul R] [Zero R] [One R]
    (α₂ α₁ α₀ γ₂ γ₀ : R) :
    IsDoublyConfluentQHeun1 α₂ α₁ α₀ γ₂ γ₀ ↔ α₂ = 0 ∧ α₁ = 1 ∧ α₀ = 0 ∧ γ₂ * γ₀ ≠ 0 :=
  Iff.rfl

@[simp, grind =] theorem isDoublyConfluentQHeun2_iff [Mul R] [Zero R] [One R]
    (α₂ α₀ γ₂ γ₁ γ₀ : R) :
    IsDoublyConfluentQHeun2 α₂ α₀ γ₂ γ₁ γ₀ ↔ γ₂ = 0 ∧ γ₁ = 1 ∧ γ₀ = 0 ∧ α₂ * α₀ ≠ 0 :=
  Iff.rfl

@[simp, grind =] theorem isDoublyConfluentQHeun3_iff [Mul R] [Zero R]
    (α₂ α₁ α₀ γ₂ γ₁ γ₀ : R) :
    IsDoublyConfluentQHeun3 α₂ α₁ α₀ γ₂ γ₁ γ₀ ↔ α₂ = 0 ∧ γ₀ = 0 ∧ α₁ * α₀ * γ₂ * γ₁ ≠ 0 :=
  Iff.rfl

@[simp, grind =] theorem isDoublyConfluentQHeun4_iff [Mul R] [Zero R]
    (α₂ α₁ α₀ γ₂ γ₁ γ₀ : R) :
    IsDoublyConfluentQHeun4 α₂ α₁ α₀ γ₂ γ₁ γ₀ ↔ α₀ = 0 ∧ γ₂ = 0 ∧ α₂ * α₁ * γ₁ * γ₀ ≠ 0 :=
  Iff.rfl

/-- Reduced confluent $q$-Heun condition (`eq:cqHE` with $\beta_2 = 0$). -/
def IsReducedConfluentQHeun1 [Mul R] [Zero R] (α₂ α₁ α₀ β₂ γ₂ γ₀ : R) : Prop :=
  IsConfluentQHeun1 α₂ α₁ α₀ γ₂ γ₀ ∧ β₂ = 0

/-- Non-reduced confluent $q$-Heun condition (`eq:cqHE` with $\beta_2 \neq 0$). -/
def IsNonReducedConfluentQHeun1 [Mul R] [Zero R] (α₂ α₁ α₀ β₂ γ₂ γ₀ : R) : Prop :=
  IsConfluentQHeun1 α₂ α₁ α₀ γ₂ γ₀ ∧ β₂ ≠ 0

/-- Reduced confluent $q$-Heun condition for variant 2 (`eq:cqHE2` with $\beta_2 = 0$). -/
def IsReducedConfluentQHeun2 [Mul R] [Zero R] (α₂ α₀ β₂ γ₂ γ₁ γ₀ : R) : Prop :=
  IsConfluentQHeun2 α₂ α₀ γ₂ γ₁ γ₀ ∧ β₂ = 0

/-- Reduced confluent $q$-Heun condition for variant 3 (`eq:cqHE3` with $\beta_0 = 0$). -/
def IsReducedConfluentQHeun3 [Mul R] [Zero R] (α₂ α₀ β₀ γ₂ γ₁ γ₀ : R) : Prop :=
  IsConfluentQHeun3 α₂ α₀ γ₂ γ₁ γ₀ ∧ β₀ = 0

/-- Reduced confluent $q$-Heun condition for variant 4 (`eq:cqHE4` with $\beta_0 = 0$). -/
def IsReducedConfluentQHeun4 [Mul R] [Zero R] (α₂ α₁ α₀ β₀ γ₂ γ₀ : R) : Prop :=
  IsConfluentQHeun4 α₂ α₁ α₀ γ₂ γ₀ ∧ β₀ = 0

/-- Non-reduced doubly confluent $q$-Heun condition (`eq:dqHE` with $\beta_2 \neq 0$ and
$\beta_0 \neq 0$). -/
def IsNonReducedDoublyConfluentQHeun1 [Mul R] [Zero R] [One R]
    (α₂ α₁ α₀ β₂ β₀ γ₂ γ₀ : R) : Prop :=
  IsDoublyConfluentQHeun1 α₂ α₁ α₀ γ₂ γ₀ ∧ β₂ ≠ 0 ∧ β₀ ≠ 0

/-- Singly-reduced doubly confluent $q$-Heun condition (`eq:dqHE` with $\beta_2 = 0$ or
$\beta_0 = 0$). -/
def IsReducedDoublyConfluentQHeun1 [Mul R] [Zero R] [One R]
    (α₂ α₁ α₀ β₂ β₀ γ₂ γ₀ : R) : Prop :=
  IsDoublyConfluentQHeun1 α₂ α₁ α₀ γ₂ γ₀ ∧ (β₂ = 0 ∨ β₀ = 0)

/-- Doubly-reduced doubly confluent $q$-Heun condition (`eq:dqHE` with $\beta_2 = \beta_0 = 0$). -/
def IsDoublyReducedDoublyConfluentQHeun1 [Mul R] [Zero R] [One R]
    (α₂ α₁ α₀ β₂ β₀ γ₂ γ₀ : R) : Prop :=
  IsDoublyConfluentQHeun1 α₂ α₁ α₀ γ₂ γ₀ ∧ β₂ = 0 ∧ β₀ = 0

@[simp, grind =] theorem isReducedConfluentQHeun1_iff [Mul R] [Zero R]
    (α₂ α₁ α₀ β₂ γ₂ γ₀ : R) :
    IsReducedConfluentQHeun1 α₂ α₁ α₀ β₂ γ₂ γ₀ ↔ IsConfluentQHeun1 α₂ α₁ α₀ γ₂ γ₀ ∧ β₂ = 0 :=
  Iff.rfl

@[simp, grind =] theorem isNonReducedConfluentQHeun1_iff [Mul R] [Zero R]
    (α₂ α₁ α₀ β₂ γ₂ γ₀ : R) :
    IsNonReducedConfluentQHeun1 α₂ α₁ α₀ β₂ γ₂ γ₀ ↔ IsConfluentQHeun1 α₂ α₁ α₀ γ₂ γ₀ ∧ β₂ ≠ 0 :=
  Iff.rfl

@[simp, grind =] theorem isNonReducedDoublyConfluentQHeun1_iff [Mul R] [Zero R] [One R]
    (α₂ α₁ α₀ β₂ β₀ γ₂ γ₀ : R) :
    IsNonReducedDoublyConfluentQHeun1 α₂ α₁ α₀ β₂ β₀ γ₂ γ₀ ↔
      IsDoublyConfluentQHeun1 α₂ α₁ α₀ γ₂ γ₀ ∧ β₂ ≠ 0 ∧ β₀ ≠ 0 :=
  Iff.rfl

@[simp, grind =] theorem isReducedDoublyConfluentQHeun1_iff [Mul R] [Zero R] [One R]
    (α₂ α₁ α₀ β₂ β₀ γ₂ γ₀ : R) :
    IsReducedDoublyConfluentQHeun1 α₂ α₁ α₀ β₂ β₀ γ₂ γ₀ ↔
      IsDoublyConfluentQHeun1 α₂ α₁ α₀ γ₂ γ₀ ∧ (β₂ = 0 ∨ β₀ = 0) :=
  Iff.rfl

@[simp, grind =] theorem isDoublyReducedDoublyConfluentQHeun1_iff [Mul R] [Zero R] [One R]
    (α₂ α₁ α₀ β₂ β₀ γ₂ γ₀ : R) :
    IsDoublyReducedDoublyConfluentQHeun1 α₂ α₁ α₀ β₂ β₀ γ₂ γ₀ ↔
      IsDoublyConfluentQHeun1 α₂ α₁ α₀ γ₂ γ₀ ∧ β₂ = 0 ∧ β₀ = 0 :=
  Iff.rfl

end ClassificationPredicates

/-! ### Explicit Meromorphic Linear Shift Multipliers and Punctured Domains -/

section MultiplierTools

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Explicit meromorphic multiplier solving $u(q x) = (c_1 x - c_0) u(x)$ for $c_1 \neq 0$ and
$0 < \|q\| < 1$: `thetaRatio q c₁ x * linearShiftMultiplier q (c₀ / c₁) x`. -/
noncomputable def scaledLinearShiftMultiplier (q c₁ c₀ x : 𝕜) : 𝕜 :=
  thetaRatio q c₁ x * linearShiftMultiplier q (c₀ / c₁) x

theorem scaledLinearShiftMultiplier_def (q c₁ c₀ x : 𝕜) :
    scaledLinearShiftMultiplier q c₁ c₀ x =
      thetaRatio q c₁ x * linearShiftMultiplier q (c₀ / c₁) x :=
  rfl

/-- Nonvanishing of `QCalculus.scaledLinearShiftMultiplier q c₁ c₀ x` away from the discrete
zero/pole spirals of `thetaQ` and `qPochhammerInf`. -/
theorem scaledLinearShiftMultiplier_ne_zero {q c₁ c₀ x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ∀ k : ℤ, -x ≠ q ^ k) (hc1 : ∀ k : ℤ, -(c₁ * x) ≠ q ^ k)
    (hc0 : c₀ ≠ 0 → (∀ k : ℤ, -(-(c₀ / c₁) * x) ≠ q ^ k) ∧
      ∀ n : ℕ, (x / (c₀ / c₁)) * q ^ n ≠ 1) :
    scaledLinearShiftMultiplier q c₁ c₀ x ≠ 0 := by
  rw [scaledLinearShiftMultiplier_def]
  refine mul_ne_zero (thetaRatio_ne_zero hq hx hc1) ?_
  refine linearShiftMultiplier_ne_zero hq hx fun hdiv ↦ ?_
  have hc0_ne : c₀ ≠ 0 := fun h ↦ by simp [h] at hdiv
  exact hc0 hc0_ne

/-- Shift functional equation $u(q x) = (c_1 x - c_0) u(x)$ for
`QCalculus.scaledLinearShiftMultiplier`. -/
theorem scaledLinearShiftMultiplier_mul_left [CompleteSpace 𝕜]
    {q c₁ c₀ x : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hc₁ : c₁ ≠ 0) (hx : x ≠ 0)
    (htc1 : thetaQ q (c₁ * x) ≠ 0)
    (h1 : c₀ = 0 → thetaQ q (q * x) ≠ 0)
    (h2 : c₀ ≠ 0 → x ≠ c₀ / c₁ ∧ thetaQ q (-(c₀ / c₁) * x) ≠ 0 ∧
      TauCeti.qPochhammerInf (q * x / (c₀ / c₁)) q ≠ 0) :
    scaledLinearShiftMultiplier q c₁ c₀ (q * x) =
      (c₁ * x - c₀) * scaledLinearShiftMultiplier q c₁ c₀ x := by
  rw [scaledLinearShiftMultiplier_def, scaledLinearShiftMultiplier_def,
    thetaRatio_mul_left hq0 hq1 hc₁ hx htc1]
  have hm := linearShiftMultiplier_mul_left hq0 hq1 (c := c₀ / c₁) hx
    (fun hdiv ↦ h1 ((div_eq_zero_iff.mp hdiv).resolve_right hc₁))
    (fun hdiv ↦ h2 fun hc0 ↦ hdiv (by simp [hc0]))
  rw [hm]
  have hid : c₁ * (x - c₀ / c₁) = c₁ * x - c₀ := by field_simp [hc₁]
  linear_combination (thetaRatio q c₁ x * linearShiftMultiplier q (c₀ / c₁) x) * hid

/-- $q$-invariant punctured domain in `ℂ` avoiding the zero/pole spirals attached to a finite
index set of constants `c : Fin n → ℂ`: `x ≠ 0`, `x ≠ c i * q ^ k`, and `x ≠ -(c i) * q ^ k`
for all `i` and all `k : ℤ`. -/
def spiralAvoidSet {n : ℕ} (q : ℂ) (c : Fin n → ℂ) : Set ℂ :=
  {x : ℂ | x ≠ 0 ∧ ∀ i (k : ℤ), x ≠ c i * q ^ k ∧ x ≠ -c i * q ^ k}

theorem spiralAvoidSet_def {n : ℕ} (q : ℂ) (c : Fin n → ℂ) :
    spiralAvoidSet q c = {x : ℂ | x ≠ 0 ∧ ∀ i (k : ℤ), x ≠ c i * q ^ k ∧ x ≠ -c i * q ^ k} :=
  rfl

/-- `QCalculus.spiralAvoidSet` is $q$-invariant: for `q ≠ 0`, `x ∈ S` implies both `q * x ∈ S`
and `x / q ∈ S`. -/
theorem mem_spiralAvoidSet_mul_div {n : ℕ} {q : ℂ} (hq : q ≠ 0) {c : Fin n → ℂ} {x : ℂ}
    (hx : x ∈ spiralAvoidSet q c) :
    q * x ∈ spiralAvoidSet q c ∧ x / q ∈ spiralAvoidSet q c := by
  obtain ⟨hx0, hsp⟩ := hx
  refine ⟨⟨mul_ne_zero hq hx0, fun i k ↦ ?_⟩, ⟨div_ne_zero hx0 hq, fun i k ↦ ?_⟩⟩
  · constructor
    · intro h
      have h' : x = c i * q ^ (k - 1) := by
        calc x = (q * x) / q := by field_simp [hq]
          _ = (c i * q ^ k) / q := by rw [h]
          _ = c i * q ^ (k - 1) := by rw [zpow_sub₀ hq, zpow_one]; ring
      exact (hsp i (k - 1)).1 h'
    · intro h
      have h' : x = -c i * q ^ (k - 1) := by
        calc x = (q * x) / q := by field_simp [hq]
          _ = (-c i * q ^ k) / q := by rw [h]
          _ = -c i * q ^ (k - 1) := by rw [zpow_sub₀ hq, zpow_one]; ring
      exact (hsp i (k - 1)).2 h'
  · constructor
    · intro h
      have h' : x = c i * q ^ (k + 1) := by
        calc x = (x / q) * q := by field_simp [hq]
          _ = (c i * q ^ k) * q := by rw [h]
          _ = c i * q ^ (k + 1) := by rw [zpow_add₀ hq, zpow_one]; ring
      exact (hsp i (k + 1)).1 h'
    · intro h
      have h' : x = -c i * q ^ (k + 1) := by
        calc x = (x / q) * q := by field_simp [hq]
          _ = (-c i * q ^ k) * q := by rw [h]
          _ = -c i * q ^ (k + 1) := by rw [zpow_add₀ hq, zpow_one]; ring
      exact (hsp i (k + 1)).2 h'

/-- Non-emptiness of `QCalculus.spiralAvoidSet`: for any `n : ℕ`, `c : Fin n → ℂ`, and `q : ℂ`,
there exists a positive real point `x ∈ (1, 2)` belonging to `spiralAvoidSet q c`. -/
theorem exists_mem_spiralAvoidSet {n : ℕ} (q : ℂ) (c : Fin n → ℂ) :
    ∃ x : ℂ, x ∈ spiralAvoidSet q c := by
  let S_bad : Set ℝ := ⋃ (i : Fin n) (k : ℤ), {‖c i * q ^ k‖}
  have hcnt : S_bad.Countable := Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
    Set.countable_singleton _
  have hunc : ¬ (Set.Ioo (1 : ℝ) 2).Countable := by simp
  have hne : (Set.Ioo (1 : ℝ) 2 \ S_bad).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hunc (hcnt.mono hemp)
  obtain ⟨r, ⟨hr1, _⟩, hr_not⟩ := hne
  refine ⟨(r : ℂ), Complex.ofReal_ne_zero.mpr (by linarith), fun i k ↦ ?_⟩
  have hnorm : ‖(r : ℂ)‖ ≠ ‖c i * q ^ k‖ := fun h ↦ by
    apply hr_not
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩
    rw [Set.mem_singleton_iff, ← h, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  constructor
  · intro h; apply hnorm; rw [h]
  · intro h; apply hnorm; rw [h, neg_mul, norm_neg]

/-- Coefficient convergence and solution limit property as a deformation parameter $\lambda \to 0$
along $\mathcal{N}_{\neq}(0)$ for a second-order scalar $q$-difference equation
$y_1(q^2 x) - c_1(\lambda) y_1(q x) + c_0(\lambda) y_1(x) = 0$. -/
def TendstoQShiftCoeffsAtZero {𝕜 : Type*} [TopologicalSpace 𝕜] [Ring 𝕜]
    (c₁fn c₀fn : 𝕜 → 𝕜) (c₁Lim c₀Lim q x : 𝕜) : Prop :=
  Filter.Tendsto c₁fn (nhdsWithin (0 : 𝕜) {(0 : 𝕜)}ᶜ) (nhds c₁Lim) ∧
    Filter.Tendsto c₀fn (nhdsWithin (0 : 𝕜) {(0 : 𝕜)}ᶜ) (nhds c₀Lim) ∧
    ∀ y₁ : 𝕜 → 𝕜,
      (∀ᶠ lam in nhdsWithin (0 : 𝕜) {(0 : 𝕜)}ᶜ,
        y₁ (q * (q * x)) - c₁fn lam * y₁ (q * x) + c₀fn lam * y₁ x = 0) →
      y₁ (q * (q * x)) - c₁Lim * y₁ (q * x) + c₀Lim * y₁ x = 0

@[simp, grind =]
theorem tendstoQShiftCoeffsAtZero_iff {𝕜 : Type*} [TopologicalSpace 𝕜] [Ring 𝕜]
    (c₁fn c₀fn : 𝕜 → 𝕜) (c₁Lim c₀Lim q x : 𝕜) :
    TendstoQShiftCoeffsAtZero c₁fn c₀fn c₁Lim c₀Lim q x ↔
      Filter.Tendsto c₁fn (nhdsWithin (0 : 𝕜) {(0 : 𝕜)}ᶜ) (nhds c₁Lim) ∧
        Filter.Tendsto c₀fn (nhdsWithin (0 : 𝕜) {(0 : 𝕜)}ᶜ) (nhds c₀Lim) ∧
        ∀ y₁ : 𝕜 → 𝕜,
          (∀ᶠ lam in nhdsWithin (0 : 𝕜) {(0 : 𝕜)}ᶜ,
            y₁ (q * (q * x)) - c₁fn lam * y₁ (q * x) + c₀fn lam * y₁ x = 0) →
          y₁ (q * (q * x)) - c₁Lim * y₁ (q * x) + c₀Lim * y₁ x = 0 :=
  Iff.rfl

end MultiplierTools

/-! ### Non-Vacuity Witness for $D_5^{(1)}$ Lax Reduction -/

section Witnesses

/-- Non-vacuity witness: concrete nonzero parameters satisfying
$\kappa_1^2 \kappa_2^2 = q \prod_{i=1}^8 \nu_i$ yield a genuine solution of `d5LaxEq` at
$f = \nu_4$ whose quadratic $q$-difference equation is non-degenerate $q$-Heun. -/
theorem exists_d5LaxEq_nonDegen_witness :
    ∃ (ν : Fin 8 → ℚ) (κ₁ κ₂ q g : ℚ) (y : ℚ → ℚ),
      qPD5ParameterConstraint κ₁ κ₂ q ν ∧ (∀ i, ν i ≠ 0) ∧ κ₁ ≠ 0 ∧ κ₂ ≠ 0 ∧ q ≠ 0 ∧ g ≠ 0 ∧
      d5LaxEq ν κ₁ κ₂ q (ν 3) g y {2} ∧
      IsNonDegenQHeun (1 / (ν 0 * ν 1)) (κ₁ ^ 2 / (ν 0 * ν 1 * ν 6 * ν 7)) (1 : ℚ)
        (q * ν 2 * ν 3) := by
  let ν : Fin 8 → ℚ := ![1, 1, 1, 1, 1, 1, 2, 9]
  have hcon : qPD5ParameterConstraint (3 : ℚ) 1 (1 / 2) ν := by
    norm_num [qPD5ParameterConstraint_def, Fin.prod_univ_eight, ν]
  have hν : ∀ i : Fin 8, ν i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [ν]
  have hS : ∀ z ∈ ({2} : Set ℚ), z ≠ ν 3 ∧ z ≠ (1 / 2 : ℚ) * ν 3 := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    norm_num [ν]
  have hnd : IsNonDegenQHeun (1 / (ν 0 * ν 1)) (3 ^ 2 / (ν 0 * ν 1 * ν 6 * ν 7)) (1 : ℚ)
      ((1 / 2 : ℚ) * ν 2 * ν 3) := by
    refine isNonDegenQHeun_d5LaxEq_nu4 (hν 0) (hν 1) (hν 2) (hν 3) (hν 6) (hν 7) (by norm_num)
      (by norm_num)
  refine ⟨ν, 3, 1, 1 / 2, 1, fun _ ↦ 1, hcon, hν, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, hnd⟩
  rw [isQuadQShiftEqOn_d5LaxEq_nu4_iff hcon hν one_ne_zero (by norm_num) (by norm_num) hS,
    isQuadQShiftEqOn_iff]
  intro z hz
  rw [Set.mem_singleton_iff] at hz
  subst hz
  norm_num [ν]

end Witnesses

end Papers.arxiv_2505_06857
