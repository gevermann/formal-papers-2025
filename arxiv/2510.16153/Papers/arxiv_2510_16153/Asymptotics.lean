module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, Natalya Ter-Saakov,
   Doron Zeilberger, "Cutting 4 by $n$ grids into two congruent pieces", arXiv:2510.16153 (v2),
   https://arxiv.org/abs/2510.16153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16153.GeneratingFunction
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytic Convergence, Partial Fractions, and Asymptotics (`arXiv:2510.16153v2`)

Formalization of the dominant and secondary singularities of the `v2` rational generating
function, exact partial fraction decomposition over `ℝ`, numerical enclosures of the leading
growth rate and parity modulation ratio, analytic series convergence (`HasSum`) on $|x| < z$ for
both `fsm15WalkCount` and `fsm15SubCount`, and the asymptotic expansion of `arXiv:2510.16153v2`
(`decoupage.tex`, lines 226–229 and 562–583), proved under standard Lean axioms.

## Main declarations
- `dominantPoleZ`, `dominantPoleZ_def`, `dominantPoleZ_pos`, `dominantPoleZ_root`,
  `dominantPoleZ_inv_bounds`: dominant singularity $z = \frac{1}{2}\sqrt{2\sqrt{13} - 6}$ and its
  numerical enclosure $1.817354 < z^{-1} < 1.817355$.
- `asymptoticCoeffPlus`, `asymptoticCoeffPlus_def`, `asymptoticCoeffMinus`,
  `asymptoticCoeffMinus_def`, `asymptoticCoeffPlus_bounds`, `asymptoticParityRatio_bounds`:
  leading asymptotic amplitudes $c_+, c_-$ and enclosures $1.78630 < c_+ < 1.78632$ and
  $0.08416 < c_- / c_+ < 0.08418$.
- `hasSum_fsm15WalkCount`, `hasSum_fsm15SubCount`: analytic convergence on $|x| < z$.
- `fsm15WalkCount_asymptotic_tendsto`, `fsm15SubCount_asymptotic_tendsto`: asymptotic ratio
  limit $1$ as $n \to \infty$.

## Source correspondence
- `decoupage.tex` (`arXiv:2510.16153v2`): Introduction (Theorem,
  lines 226–229) and Section "Maple packages and asymptotics" (lines 562–583).
-/

public section

namespace Papers.arxiv_2510_16153

open Filter Topology
open scoped BigOperators

section SingularitiesAndBounds

/-- Dominant singularity $z = \frac{1}{2}\sqrt{2\sqrt{13} - 6} \approx 0.5502505227$ of the
ordinary generating function (`decoupage.tex`, lines 574–577). -/
noncomputable def dominantPoleZ : ℝ :=
  Real.sqrt (2 * Real.sqrt 13 - 6) / 2

/-- Definitional unfolding of `dominantPoleZ`. -/
lemma dominantPoleZ_def : dominantPoleZ = Real.sqrt (2 * Real.sqrt 13 - 6) / 2 := by
  unfold dominantPoleZ
  rfl

/-- Leading asymptotic coefficient of $z^{-n}$ (`decoupage.tex`, line 580). -/
noncomputable def asymptoticCoeffPlus : ℝ :=
  (22 * dominantPoleZ ^ 2 + 46 + 34 * dominantPoleZ ^ 3 + 103 * dominantPoleZ) /
    (117 * dominantPoleZ)

/-- Definitional unfolding of `asymptoticCoeffPlus`. -/
lemma asymptoticCoeffPlus_def :
    asymptoticCoeffPlus =
      (22 * dominantPoleZ ^ 2 + 46 + 34 * dominantPoleZ ^ 3 + 103 * dominantPoleZ) /
        (117 * dominantPoleZ) := by
  unfold asymptoticCoeffPlus
  rfl

/-- Leading asymptotic coefficient of $(-z)^{-n}$ (`decoupage.tex`, line 581, evaluating the outer
pole factor at $w = -z$). -/
noncomputable def asymptoticCoeffMinus : ℝ :=
  (22 * dominantPoleZ ^ 2 + 46 - 34 * dominantPoleZ ^ 3 - 103 * dominantPoleZ) /
    (117 * (-dominantPoleZ))

/-- Definitional unfolding of `asymptoticCoeffMinus`. -/
lemma asymptoticCoeffMinus_def :
    asymptoticCoeffMinus =
      (22 * dominantPoleZ ^ 2 + 46 - 34 * dominantPoleZ ^ 3 - 103 * dominantPoleZ) /
        (117 * (-dominantPoleZ)) := by
  unfold asymptoticCoeffMinus
  rfl

private noncomputable def secondaryPoleU : ℝ := Real.sqrt (Real.sqrt 2 - 1)

private lemma sqrt13_bounds :
    (3605551275 / 1000000000 : ℝ) < Real.sqrt 13 ∧
      Real.sqrt 13 < (3605551276 / 1000000000 : ℝ) :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num,
   by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private lemma sqrt2_bounds :
    (141421 / 100000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (141422 / 100000 : ℝ) :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num,
   by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- Positivity of the dominant singularity $z > 0$. -/
theorem dominantPoleZ_pos : 0 < dominantPoleZ := by
  rw [dominantPoleZ_def]
  have h13 := sqrt13_bounds.1
  exact div_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num)

private lemma dominantPoleZ_sq : dominantPoleZ ^ 2 = (Real.sqrt 13 - 3) / 2 := by
  rw [dominantPoleZ_def]
  have h13 := sqrt13_bounds.1
  rw [div_pow, Real.sq_sqrt (by linarith)]
  ring

/-- The dominant singularity $z$ satisfies $z^4 + 3z^2 - 1 = 0$. -/
theorem dominantPoleZ_root : dominantPoleZ ^ 4 + 3 * dominantPoleZ ^ 2 - 1 = 0 := by
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  rw [show dominantPoleZ ^ 4 = (dominantPoleZ ^ 2) ^ 2 by ring, dominantPoleZ_sq]
  linear_combination (1 / 4 : ℝ) * hsq

private lemma dominantPoleZ_bounds :
    (550250522 / 1000000000 : ℝ) < dominantPoleZ ∧
      dominantPoleZ < (550250523 / 1000000000 : ℝ) := by
  have h13 := sqrt13_bounds
  have hsq := dominantPoleZ_sq
  have hz := dominantPoleZ_pos.le
  refine ⟨(sq_lt_sq₀ (by norm_num) hz).mp ?_, (sq_lt_sq₀ hz (by norm_num)).mp ?_⟩
  · rw [hsq]; norm_num; linarith [h13.1]
  · rw [hsq]; norm_num; linarith [h13.2]

private lemma secondaryPoleU_pos : 0 < secondaryPoleU := by
  rw [secondaryPoleU]
  have h2 := sqrt2_bounds.1
  exact Real.sqrt_pos.mpr (by linarith)

private lemma secondaryPoleU_sq : secondaryPoleU ^ 2 = Real.sqrt 2 - 1 := by
  rw [secondaryPoleU]
  have h2 := sqrt2_bounds.1
  exact Real.sq_sqrt (by linarith)

private lemma secondaryPoleU_root : secondaryPoleU ^ 4 + 2 * secondaryPoleU ^ 2 - 1 = 0 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [show secondaryPoleU ^ 4 = (secondaryPoleU ^ 2) ^ 2 by ring, secondaryPoleU_sq]
  linear_combination hsq

private lemma secondaryPoleU_bounds :
    (64 / 100 : ℝ) < secondaryPoleU ∧ secondaryPoleU < (65 / 100 : ℝ) := by
  have h2 := sqrt2_bounds
  have hsq := secondaryPoleU_sq
  have hu := secondaryPoleU_pos
  exact ⟨by nlinarith [h2.1, sq_nonneg (secondaryPoleU - 64 / 100)],
    by nlinarith [h2.2, sq_nonneg (secondaryPoleU - 65 / 100)]⟩

/-- Numerical enclosure $1.817354 < z^{-1} < 1.817355$ (`decoupage.tex`, line 576). -/
theorem dominantPoleZ_inv_bounds : 1.817354 < dominantPoleZ⁻¹ ∧ dominantPoleZ⁻¹ < 1.817355 := by
  obtain ⟨hlo, hhi⟩ := dominantPoleZ_bounds
  have hz := dominantPoleZ_pos
  have hinv := mul_inv_cancel₀ hz.ne'
  have hinv_pos := inv_pos.mpr hz
  constructor <;> nlinarith

/-- Polynomial form of `asymptoticCoeffPlus` using $z^{-1} = z^3 + 3z$. -/
lemma asymptoticCoeffPlus_eq_poly :
    asymptoticCoeffPlus =
      (46 * dominantPoleZ ^ 3 + 34 * dominantPoleZ ^ 2 + 160 * dominantPoleZ + 103) / 117 := by
  have hz := dominantPoleZ_pos.ne'
  have hz_root := dominantPoleZ_root
  rw [asymptoticCoeffPlus_def]
  field_simp [hz]
  linear_combination -46 * hz_root

/-- Polynomial form of `asymptoticCoeffMinus` using $z^{-1} = z^3 + 3z$. -/
lemma asymptoticCoeffMinus_eq_poly :
    asymptoticCoeffMinus =
      (-46 * dominantPoleZ ^ 3 + 34 * dominantPoleZ ^ 2 - 160 * dominantPoleZ + 103) / 117 := by
  have hz := dominantPoleZ_pos.ne'
  have hz_root := dominantPoleZ_root
  rw [asymptoticCoeffMinus_def]
  field_simp [hz]
  linear_combination 46 * hz_root

/-- Numerical enclosure $1.78630 < c_+ < 1.78632$ for the leading asymptotic amplitude
(`decoupage.tex`, lines 228 and 580–582). -/
theorem asymptoticCoeffPlus_bounds :
    1.78630 < asymptoticCoeffPlus ∧ asymptoticCoeffPlus < 1.78632 := by
  obtain ⟨hlo, hhi⟩ := dominantPoleZ_bounds
  rw [asymptoticCoeffPlus_eq_poly]
  have hz2_lo : (0.302775 : ℝ) < dominantPoleZ ^ 2 := by nlinarith
  have hz2_hi : dominantPoleZ ^ 2 < (0.302776 : ℝ) := by nlinarith
  have hz3_lo : (0.166602 : ℝ) < dominantPoleZ ^ 3 := by nlinarith
  have hz3_hi : dominantPoleZ ^ 3 < (0.166603 : ℝ) := by nlinarith
  constructor <;> linarith

private lemma asymptoticCoeffMinus_bounds :
    (0.150345 : ℝ) < asymptoticCoeffMinus ∧ asymptoticCoeffMinus < (0.150348 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := dominantPoleZ_bounds
  rw [asymptoticCoeffMinus_eq_poly]
  have hz2_lo : (0.302775 : ℝ) < dominantPoleZ ^ 2 := by nlinarith
  have hz2_hi : dominantPoleZ ^ 2 < (0.302776 : ℝ) := by nlinarith
  have hz3_lo : (0.166602 : ℝ) < dominantPoleZ ^ 3 := by nlinarith
  have hz3_hi : dominantPoleZ ^ 3 < (0.166603 : ℝ) := by nlinarith
  constructor <;> linarith

/-- Numerical enclosure $0.08416 < c_- / c_+ < 0.08418$ for the parity modulation ratio in
$c_n \sim c_+ (1 + (c_- / c_+) (-1)^n) z^{-n} \approx 1.78631 (1 + 0.08417 (-1)^n) z^{-n}$
(`decoupage.tex`, lines 228 and 580–582). -/
theorem asymptoticParityRatio_bounds :
    0.08416 < asymptoticCoeffMinus / asymptoticCoeffPlus ∧
      asymptoticCoeffMinus / asymptoticCoeffPlus < 0.08418 := by
  obtain ⟨hcplo, hcphi⟩ := asymptoticCoeffPlus_bounds
  obtain ⟨hcmlo, hcmhi⟩ := asymptoticCoeffMinus_bounds
  exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
    (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

end SingularitiesAndBounds

section PartialFractionsAndPowerSeries

private noncomputable def alpha3 : ℝ := (2 - 68 * dominantPoleZ ^ 2) / 117

private noncomputable def beta3 : ℝ := (44 - 92 * dominantPoleZ ^ 2) / 117

private noncomputable def dPlus : ℝ :=
  (-3 * secondaryPoleU ^ 3 - 3 * secondaryPoleU ^ 2 - 8 * secondaryPoleU - 6) / 8

private noncomputable def dMinus : ℝ :=
  (3 * secondaryPoleU ^ 3 - 3 * secondaryPoleU ^ 2 + 8 * secondaryPoleU - 6) / 8

private noncomputable def alpha2 : ℝ := 3 * secondaryPoleU ^ 2 / 4

private noncomputable def beta2 : ℝ := (3 * secondaryPoleU ^ 2 - 2) / 4

private lemma rational_partial_fraction_step1 (x : ℝ)
    (hx1m : x - 1 ≠ 0) (hx1p : x + 1 ≠ 0)
    (hx3 : x ^ 4 + 3 * x ^ 2 - 1 ≠ 0) (hx2 : x ^ 4 + 2 * x ^ 2 - 1 ≠ 0) :
    (fsm15NumeratorPoly.map (algebraMap ℚ ℝ)).eval x /
      (gfDenominatorPoly.map (algebraMap ℚ ℝ)).eval x =
      -1 + (1 / 6) / (x - 1) ^ 2 + (-11 / 36) / (x - 1) + (1 / 4) / (x + 1) +
        (x + 1) * (x ^ 2 + 2 * x + 3) / (2 * (x ^ 4 + 2 * x ^ 2 - 1)) +
        (-2 * (2 * x ^ 3 + 5 * x ^ 2 + 14 * x + 8)) / (9 * (x ^ 4 + 3 * x ^ 2 - 1)) := by
  have hnum : (fsm15NumeratorPoly.map (algebraMap ℚ ℝ)).eval x =
      x * (1 + 2 * x - 4 * x ^ 2 - 5 * x ^ 3 + 5 * x ^ 4 + 2 * x ^ 5 + x ^ 6 +
        4 * x ^ 7 - 4 * x ^ 8 + x ^ 9 - x ^ 10) := by
    rw [fsm15NumeratorPoly_def]
    simp
  have hden : (gfDenominatorPoly.map (algebraMap ℚ ℝ)).eval x =
      (x - 1) ^ 2 * (x + 1) * (x ^ 4 + 2 * x ^ 2 - 1) * (x ^ 4 + 3 * x ^ 2 - 1) := by
    rw [gfDenominatorPoly_def]
    simp
  have hd1 : (x - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hx1m
  have hq2 : 2 * (x ^ 4 + 2 * x ^ 2 - 1) ≠ 0 := mul_ne_zero (by norm_num) hx2
  have hq3 : 9 * (x ^ 4 + 3 * x ^ 2 - 1) ≠ 0 := mul_ne_zero (by norm_num) hx3
  have hq1 : 18 * (x - 1) ^ 2 * (x + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hd1) hx1p
  have hlin : -1 + (1 / 6) / (x - 1) ^ 2 + (-11 / 36) / (x - 1) + (1 / 4) / (x + 1) =
      (-18 * x ^ 3 + 17 * x ^ 2 + 12 * x - 5) / (18 * (x - 1) ^ 2 * (x + 1)) := by
    rw [show (-1 : ℝ) + (1 / 6) / (x - 1) ^ 2 = (-1) / 1 + (1 / 6) / (x - 1) ^ 2 by norm_num,
      div_add_div _ _ one_ne_zero hd1,
      div_add_div _ _ (mul_ne_zero one_ne_zero hd1) hx1m,
      div_add_div _ _ (mul_ne_zero (mul_ne_zero one_ne_zero hd1) hx1m) hx1p,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero hd1) hx1m) hx1p) hq1]
    ring
  have hden_ne : (x - 1) ^ 2 * (x + 1) * (x ^ 4 + 2 * x ^ 2 - 1) *
      (x ^ 4 + 3 * x ^ 2 - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hx1p) hx2) hx3
  rw [hnum, hden, hlin, div_add_div _ _ hq1 hq2,
    div_add_div _ _ (mul_ne_zero hq1 hq2) hq3,
    div_eq_div_iff hden_ne (mul_ne_zero (mul_ne_zero hq1 hq2) hq3)]
  ring

private lemma rational_partial_fraction_step2 (x : ℝ)
    (hx3 : x ^ 4 + 3 * x ^ 2 - 1 ≠ 0)
    (h1 : 1 - x / dominantPoleZ ≠ 0) (h2 : 1 + x / dominantPoleZ ≠ 0)
    (h3 : 1 + dominantPoleZ ^ 2 * x ^ 2 ≠ 0) :
    (-2 * (2 * x ^ 3 + 5 * x ^ 2 + 14 * x + 8)) / (9 * (x ^ 4 + 3 * x ^ 2 - 1)) =
      asymptoticCoeffPlus * (1 - x / dominantPoleZ)⁻¹ +
        asymptoticCoeffMinus * (1 + x / dominantPoleZ)⁻¹ +
        (alpha3 + beta3 * x) * (1 + dominantPoleZ ^ 2 * x ^ 2)⁻¹ := by
  let z := dominantPoleZ
  have hz : z ≠ 0 := dominantPoleZ_pos.ne'
  have hz_root : z ^ 4 + 3 * z ^ 2 - 1 = 0 := dominantPoleZ_root
  have hcp : 117 * asymptoticCoeffPlus = 46 * z ^ 3 + 34 * z ^ 2 + 160 * z + 103 := by
    rw [asymptoticCoeffPlus_eq_poly]
    ring
  have hcm : 117 * asymptoticCoeffMinus = -46 * z ^ 3 + 34 * z ^ 2 - 160 * z + 103 := by
    rw [asymptoticCoeffMinus_eq_poly]
    ring
  have ha3 : 117 * alpha3 = 2 - 68 * z ^ 2 := by dsimp [alpha3, z]; ring
  have hb3 : 117 * beta3 = 44 - 92 * z ^ 2 := by dsimp [beta3, z]; ring
  have h1' : z - x ≠ 0 := fun h ↦ h1 (by
    have hx : x = z := by linarith
    dsimp [z] at hx
    rw [hx, div_self hz, sub_self])
  have h2' : z + x ≠ 0 := fun h ↦ h2 (by
    have hx : x = -z := by linarith
    dsimp [z] at hx
    rw [hx, neg_div, div_self hz, add_neg_cancel])
  have h3' : 1 + z ^ 2 * x ^ 2 ≠ 0 := h3
  have hinv1 : (1 - x / z)⁻¹ = z * (z - x)⁻¹ := by
    rw [show 1 - x / z = (z - x) / z by field_simp, inv_div, div_eq_mul_inv]
  have hinv2 : (1 + x / z)⁻¹ = z * (z + x)⁻¹ := by
    rw [show 1 + x / z = (z + x) / z by field_simp, inv_div, div_eq_mul_inv]
  change (-2 * (2 * x ^ 3 + 5 * x ^ 2 + 14 * x + 8)) / (9 * (x ^ 4 + 3 * x ^ 2 - 1)) =
    asymptoticCoeffPlus * (1 - x / z)⁻¹ + asymptoticCoeffMinus * (1 + x / z)⁻¹ +
      (alpha3 + beta3 * x) * (1 + z ^ 2 * x ^ 2)⁻¹
  rw [hinv1, hinv2]
  simp only [← div_eq_mul_inv, ← mul_div_assoc]
  rw [div_add_div _ _ h1' h2', div_add_div _ _ (mul_ne_zero h1' h2') h3',
    div_eq_div_iff (mul_ne_zero (by norm_num) hx3) (mul_ne_zero (mul_ne_zero h1' h2') h3')]
  apply mul_left_cancel₀ (by norm_num : (13 : ℝ) ≠ 0)
  linear_combination
    (-44 * x ^ 7 - 2 * x ^ 6 - 184 * x ^ 5 - 136 * x ^ 4 - 320 * x ^ 3 - 206 * x ^ 2 +
      z ^ 2 * (-92 * x ^ 7 - 68 * x ^ 6 - 276 * x ^ 5 - 204 * x ^ 4 + 92 * x ^ 3 + 68 * x ^ 2)) *
      hz_root -
    ((x ^ 4 + 3 * x ^ 2 - 1) * (z ^ 2 + z * x) * (1 + z ^ 2 * x ^ 2)) * hcp -
    ((x ^ 4 + 3 * x ^ 2 - 1) * (z ^ 2 - z * x) * (1 + z ^ 2 * x ^ 2)) * hcm -
    ((x ^ 4 + 3 * x ^ 2 - 1) * (z ^ 2 - x ^ 2)) * ha3 -
    (x * (x ^ 4 + 3 * x ^ 2 - 1) * (z ^ 2 - x ^ 2)) * hb3

private lemma rational_partial_fraction_step3 (x : ℝ)
    (hx2 : x ^ 4 + 2 * x ^ 2 - 1 ≠ 0)
    (h1 : 1 - x / secondaryPoleU ≠ 0) (h2 : 1 + x / secondaryPoleU ≠ 0)
    (h3 : 1 + secondaryPoleU ^ 2 * x ^ 2 ≠ 0) :
    (x + 1) * (x ^ 2 + 2 * x + 3) / (2 * (x ^ 4 + 2 * x ^ 2 - 1)) =
      dPlus * (1 - x / secondaryPoleU)⁻¹ +
        dMinus * (1 + x / secondaryPoleU)⁻¹ +
        (alpha2 + beta2 * x) * (1 + secondaryPoleU ^ 2 * x ^ 2)⁻¹ := by
  let u := secondaryPoleU
  have hu : u ≠ 0 := secondaryPoleU_pos.ne'
  have hu_root : u ^ 4 + 2 * u ^ 2 - 1 = 0 := secondaryPoleU_root
  have hdp : 8 * dPlus = -3 * u ^ 3 - 3 * u ^ 2 - 8 * u - 6 := by dsimp [dPlus, u]; ring
  have hdm : 8 * dMinus = 3 * u ^ 3 - 3 * u ^ 2 + 8 * u - 6 := by dsimp [dMinus, u]; ring
  have ha2 : 8 * alpha2 = 6 * u ^ 2 := by dsimp [alpha2, u]; ring
  have hb2 : 8 * beta2 = 6 * u ^ 2 - 4 := by dsimp [beta2, u]; ring
  have h1' : u - x ≠ 0 := fun h ↦ h1 (by
    have hx : x = u := by linarith
    dsimp [u] at hx
    rw [hx, div_self hu, sub_self])
  have h2' : u + x ≠ 0 := fun h ↦ h2 (by
    have hx : x = -u := by linarith
    dsimp [u] at hx
    rw [hx, neg_div, div_self hu, add_neg_cancel])
  have h3' : 1 + u ^ 2 * x ^ 2 ≠ 0 := h3
  have hinv1 : (1 - x / u)⁻¹ = u * (u - x)⁻¹ := by
    rw [show 1 - x / u = (u - x) / u by field_simp, inv_div, div_eq_mul_inv]
  have hinv2 : (1 + x / u)⁻¹ = u * (u + x)⁻¹ := by
    rw [show 1 + x / u = (u + x) / u by field_simp, inv_div, div_eq_mul_inv]
  change (x + 1) * (x ^ 2 + 2 * x + 3) / (2 * (x ^ 4 + 2 * x ^ 2 - 1)) =
    dPlus * (1 - x / u)⁻¹ + dMinus * (1 + x / u)⁻¹ +
      (alpha2 + beta2 * x) * (1 + u ^ 2 * x ^ 2)⁻¹
  rw [hinv1, hinv2]
  simp only [← div_eq_mul_inv, ← mul_div_assoc]
  rw [div_add_div _ _ h1' h2', div_add_div _ _ (mul_ne_zero h1' h2') h3',
    div_eq_div_iff (mul_ne_zero (by norm_num) hx2) (mul_ne_zero (mul_ne_zero h1' h2') h3')]
  apply mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
  linear_combination
    (u ^ 2 * (6 * x ^ 7 + 6 * x ^ 6 + 12 * x ^ 5 + 12 * x ^ 4 - 6 * x ^ 3 - 6 * x ^ 2) +
      4 * x ^ 7 + 12 * x ^ 5 + 12 * x ^ 4 + 16 * x ^ 3 + 12 * x ^ 2) * hu_root -
    ((x ^ 4 + 2 * x ^ 2 - 1) * (u ^ 2 + u * x) * (1 + u ^ 2 * x ^ 2)) * hdp -
    ((x ^ 4 + 2 * x ^ 2 - 1) * (u ^ 2 - u * x) * (1 + u ^ 2 * x ^ 2)) * hdm -
    ((x ^ 4 + 2 * x ^ 2 - 1) * (u ^ 2 - x ^ 2)) * ha2 -
    (x * (x ^ 4 + 2 * x ^ 2 - 1) * (u ^ 2 - x ^ 2)) * hb2

private noncomputable def quadTerm (a b r : ℝ) (n : ℕ) : ℝ :=
  if Even n then a * (-r ^ 2) ^ (n / 2) else b * (-r ^ 2) ^ (n / 2)

private lemma hasSum_quadTerm {a b r x : ℝ} (hrx : |r * x| < 1) :
    HasSum (fun n : ℕ ↦ quadTerm a b r n * x ^ n) ((a + b * x) * (1 + r ^ 2 * x ^ 2)⁻¹) := by
  have hq : |-(r ^ 2 * x ^ 2)| < 1 := by
    rw [abs_neg, show r ^ 2 * x ^ 2 = (r * x) ^ 2 by ring, abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hrx (by decide)
  have hgeom := hasSum_geometric_of_abs_lt_one hq
  have heven : HasSum (fun m : ℕ ↦ quadTerm a b r (2 * m) * x ^ (2 * m))
      (a * (1 + r ^ 2 * x ^ 2)⁻¹) := by
    have h1 := hgeom.mul_left a
    have heq : (fun m : ℕ ↦ a * (-(r ^ 2 * x ^ 2)) ^ m) =
        (fun m : ℕ ↦ quadTerm a b r (2 * m) * x ^ (2 * m)) := by
      ext m
      simp only [quadTerm, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (even_two_mul m))),
        show 2 * m / 2 = m by omega, pow_mul]
      ring
    rw [heq, sub_neg_eq_add] at h1
    exact h1
  have hodd : HasSum (fun m : ℕ ↦ quadTerm a b r (2 * m + 1) * x ^ (2 * m + 1))
      ((b * x) * (1 + r ^ 2 * x ^ 2)⁻¹) := by
    have h1 := hgeom.mul_left (b * x)
    have heq : (fun m : ℕ ↦ (b * x) * (-(r ^ 2 * x ^ 2)) ^ m) =
        (fun m : ℕ ↦ quadTerm a b r (2 * m + 1) * x ^ (2 * m + 1)) := by
      ext m
      have hne : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
      simp only [quadTerm, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)),
        show (2 * m + 1) / 2 = m by omega, pow_succ, pow_mul]
      ring
    rw [heq, sub_neg_eq_add] at h1
    exact h1
  have hcomb := heven.even_add_odd (f := fun n : ℕ ↦ quadTerm a b r n * x ^ n) hodd
  rwa [show a * (1 + r ^ 2 * x ^ 2)⁻¹ + (b * x) * (1 + r ^ 2 * x ^ 2)⁻¹ =
    (a + b * x) * (1 + r ^ 2 * x ^ 2)⁻¹ by ring] at hcomb

private lemma hasSum_pole_pos (c : ℝ) {r x : ℝ} (hxr : |x / r| < 1) :
    HasSum (fun n : ℕ ↦ (c * r⁻¹ ^ n) * x ^ n) (c * (1 - x / r)⁻¹) := by
  have h := (hasSum_geometric_of_abs_lt_one hxr).mul_left c
  rwa [show (fun n : ℕ ↦ c * (x / r) ^ n) = (fun n : ℕ ↦ (c * r⁻¹ ^ n) * x ^ n) by
    ext n; rw [div_eq_mul_inv, mul_pow]; ring] at h

private lemma hasSum_pole_neg (c : ℝ) {r x : ℝ} (hxr : |-(x / r)| < 1) :
    HasSum (fun n : ℕ ↦ (c * (-r)⁻¹ ^ n) * x ^ n) (c * (1 + x / r)⁻¹) := by
  have h := (hasSum_geometric_of_abs_lt_one hxr).mul_left c
  rw [show (fun n : ℕ ↦ c * (-(x / r)) ^ n) = (fun n : ℕ ↦ (c * (-r)⁻¹ ^ n) * x ^ n) by
    ext n
    rw [show -(x / r) = (-r)⁻¹ * x by rw [inv_neg, neg_mul, div_eq_mul_inv, mul_comm], mul_pow]
    ring, sub_neg_eq_add] at h
  exact h

private noncomputable def closedFormWalkCoeff (n : ℕ) : ℝ :=
  -(if n = 0 then (1 : ℝ) else 0) +
    ((6 * (n : ℝ) + 17) / 36 + (1 / 4 : ℝ) * (-1 : ℝ) ^ n) +
    asymptoticCoeffPlus * dominantPoleZ⁻¹ ^ n +
    asymptoticCoeffMinus * (-dominantPoleZ)⁻¹ ^ n +
    quadTerm alpha3 beta3 dominantPoleZ n +
    dPlus * secondaryPoleU⁻¹ ^ n +
    dMinus * (-secondaryPoleU)⁻¹ ^ n +
    quadTerm alpha2 beta2 secondaryPoleU n

private lemma gfDenominatorPoly_eval_ne_zero {x : ℝ} (hx : |x| < dominantPoleZ) :
    (gfDenominatorPoly.map (algebraMap ℚ ℝ)).eval x ≠ 0 := by
  have hz_pos := dominantPoleZ_pos
  have hu_pos := secondaryPoleU_pos
  have hz_lt1 : dominantPoleZ < 1 := by linarith [dominantPoleZ_bounds.2]
  have hz_lt_u : dominantPoleZ < secondaryPoleU := by
    linarith [dominantPoleZ_bounds.2, secondaryPoleU_bounds.1]
  have hx1 : |x| < 1 := lt_trans hx hz_lt1
  have hx_u : |x| < secondaryPoleU := lt_trans hx hz_lt_u
  have hx1m : x - 1 ≠ 0 := fun h ↦ by
    rw [sub_eq_zero.mp h, abs_one] at hx1
    linarith
  have hx1p : x + 1 ≠ 0 := fun h ↦ by
    rw [show x = -1 by linarith, abs_neg, abs_one] at hx1
    linarith
  have hbiquad : ∀ {c r : ℝ}, 0 < r → |x| < r → r ^ 4 + c * r ^ 2 - 1 = 0 →
      x ^ 4 + c * x ^ 2 - 1 ≠ 0 := by
    intro c r hr0 hxr hroot h
    have hprod := congrArg (fun t ↦ r ^ 2 * t) h
    rw [show r ^ 2 * (x ^ 4 + c * x ^ 2 - 1) = (x ^ 2 - r ^ 2) * (1 + r ^ 2 * x ^ 2) by
      linear_combination x ^ 2 * hroot, mul_zero] at hprod
    rcases mul_eq_zero.mp hprod with hxr2 | h3
    · have := (sq_eq_sq₀ (abs_nonneg x) hr0.le).mp (by simpa [sq_abs] using sub_eq_zero.mp hxr2)
      linarith
    · nlinarith [sq_nonneg (r * x)]
  have hx3 : x ^ 4 + 3 * x ^ 2 - 1 ≠ 0 := hbiquad hz_pos hx dominantPoleZ_root
  have hx2 : x ^ 4 + 2 * x ^ 2 - 1 ≠ 0 := hbiquad hu_pos hx_u secondaryPoleU_root
  rw [gfDenominatorPoly_def]
  simp [hx1m, hx1p, hx2, hx3]

private lemma hasSum_closedFormWalkCoeff {x : ℝ} (hx : |x| < dominantPoleZ) :
    HasSum (fun n : ℕ ↦ closedFormWalkCoeff n * x ^ n)
      ((fsm15NumeratorPoly.map (algebraMap ℚ ℝ)).eval x /
        (gfDenominatorPoly.map (algebraMap ℚ ℝ)).eval x) := by
  have hz_pos := dominantPoleZ_pos
  have hu_pos := secondaryPoleU_pos
  have hz_lt1 : dominantPoleZ < 1 := by linarith [dominantPoleZ_bounds.2]
  have hz_lt_u : dominantPoleZ < secondaryPoleU := by
    linarith [dominantPoleZ_bounds.2, secondaryPoleU_bounds.1]
  have hx1 : |x| < 1 := lt_trans hx hz_lt1
  have hx_u : |x| < secondaryPoleU := lt_trans hx hz_lt_u
  have hxz : |x / dominantPoleZ| < 1 := by
    rw [abs_div, abs_of_pos hz_pos, div_lt_one hz_pos]
    exact hx
  have hxu : |x / secondaryPoleU| < 1 := by
    rw [abs_div, abs_of_pos hu_pos, div_lt_one hu_pos]
    exact hx_u
  have hzx : |dominantPoleZ * x| < 1 := by
    rw [abs_mul, abs_of_pos hz_pos]
    nlinarith [abs_nonneg x, dominantPoleZ_bounds.2]
  have hux : |secondaryPoleU * x| < 1 := by
    rw [abs_mul, abs_of_pos hu_pos]
    nlinarith [abs_nonneg x, secondaryPoleU_bounds.2]
  have hx1m : x - 1 ≠ 0 := fun h ↦ by
    rw [sub_eq_zero.mp h, abs_one] at hx1
    linarith
  have hx1p : x + 1 ≠ 0 := fun h ↦ by
    rw [show x = -1 by linarith, abs_neg, abs_one] at hx1
    linarith
  have hs_const : HasSum (fun n : ℕ ↦ (-(if n = 0 then (1 : ℝ) else 0)) * x ^ n) (-1) := by
    have hfun : (fun n : ℕ ↦ (-(if n = 0 then (1 : ℝ) else 0)) * x ^ n) =
        fun n : ℕ ↦ if n = 0 then (-1 : ℝ) else 0 := by
      ext n
      split_ifs with hn
      · subst hn; simp
      · simp
    rw [hfun]
    exact hasSum_ite_eq 0 (-1)
  have hs_lin :
      HasSum (fun n : ℕ ↦ ((6 * (n : ℝ) + 17) / 36 + (1 / 4 : ℝ) * (-1 : ℝ) ^ n) * x ^ n)
        ((1 / 6) / (x - 1) ^ 2 + (-11 / 36) / (x - 1) + (1 / 4) / (x + 1)) := by
    have hs_n := hasSum_coe_mul_geometric_of_norm_lt_one (r := x)
      (by simpa [Real.norm_eq_abs] using hx1)
    have hs_alt := (hasSum_geometric_of_abs_lt_one (r := -x)
      (by simpa [abs_neg] using hx1)).mul_left (1 / 4 : ℝ)
    have hlin := ((hs_n.mul_left (1 / 6 : ℝ)).add
      ((hasSum_geometric_of_abs_lt_one hx1).mul_left (17 / 36 : ℝ))).add hs_alt
    have h1mx : 1 - x ≠ 0 := fun h ↦ hx1m (by linarith)
    have h1px : 1 - -x ≠ 0 := fun h ↦ hx1p (by linarith)
    have hval : (1 / 6 : ℝ) * (x / (1 - x) ^ 2) + (17 / 36 : ℝ) * (1 - x)⁻¹ +
        (1 / 4 : ℝ) * (1 - -x)⁻¹ =
        (1 / 6) / (x - 1) ^ 2 + (-11 / 36) / (x - 1) + (1 / 4) / (x + 1) := by
      field_simp [hx1m, hx1p, h1mx, h1px]
      ring
    have hfun : (fun n : ℕ ↦ (1 / 6 : ℝ) * ((n : ℝ) * x ^ n) + (17 / 36 : ℝ) * x ^ n +
        (1 / 4 : ℝ) * (-x) ^ n) =
        fun n : ℕ ↦ ((6 * (n : ℝ) + 17) / 36 + (1 / 4 : ℝ) * (-1 : ℝ) ^ n) * x ^ n := by
      ext n
      rw [show (-x) ^ n = (-1 : ℝ) ^ n * x ^ n by rw [← neg_one_mul x, mul_pow]]
      ring
    rwa [hfun, hval] at hlin
  have htot := ((((((hs_const.add hs_lin).add (hasSum_pole_pos asymptoticCoeffPlus hxz)).add
    (hasSum_pole_neg asymptoticCoeffMinus (r := dominantPoleZ) (by rwa [abs_neg]))).add
    (hasSum_quadTerm (a := alpha3) (b := beta3) hzx)).add
    (hasSum_pole_pos dPlus hxu)).add
    (hasSum_pole_neg dMinus (r := secondaryPoleU) (by rwa [abs_neg]))).add
    (hasSum_quadTerm (a := alpha2) (b := beta2) hux)
  rw [show (fun n : ℕ ↦
      (-(if n = 0 then (1 : ℝ) else 0)) * x ^ n +
      ((6 * (n : ℝ) + 17) / 36 + (1 / 4 : ℝ) * (-1 : ℝ) ^ n) * x ^ n +
      (asymptoticCoeffPlus * dominantPoleZ⁻¹ ^ n) * x ^ n +
      (asymptoticCoeffMinus * (-dominantPoleZ)⁻¹ ^ n) * x ^ n +
      quadTerm alpha3 beta3 dominantPoleZ n * x ^ n +
      (dPlus * secondaryPoleU⁻¹ ^ n) * x ^ n +
      (dMinus * (-secondaryPoleU)⁻¹ ^ n) * x ^ n +
      quadTerm alpha2 beta2 secondaryPoleU n * x ^ n) =
      (fun n : ℕ ↦ closedFormWalkCoeff n * x ^ n) by
        ext n; dsimp [closedFormWalkCoeff]; ring] at htot
  have h1z_ne : 1 - x / dominantPoleZ ≠ 0 := fun h ↦ by
    rw [show x / dominantPoleZ = 1 by linarith, abs_one] at hxz
    linarith
  have h2z_ne : 1 + x / dominantPoleZ ≠ 0 := fun h ↦ by
    rw [show x / dominantPoleZ = -1 by linarith, abs_neg, abs_one] at hxz
    linarith
  have h3z_ne : 1 + dominantPoleZ ^ 2 * x ^ 2 ≠ 0 := by nlinarith [sq_nonneg (dominantPoleZ * x)]
  have h1u_ne : 1 - x / secondaryPoleU ≠ 0 := fun h ↦ by
    rw [show x / secondaryPoleU = 1 by linarith, abs_one] at hxu
    linarith
  have h2u_ne : 1 + x / secondaryPoleU ≠ 0 := fun h ↦ by
    rw [show x / secondaryPoleU = -1 by linarith, abs_neg, abs_one] at hxu
    linarith
  have h3u_ne : 1 + secondaryPoleU ^ 2 * x ^ 2 ≠ 0 := by
    nlinarith [sq_nonneg (secondaryPoleU * x)]
  have hbiquad : ∀ {c r : ℝ}, 0 < r → |x| < r → r ^ 4 + c * r ^ 2 - 1 = 0 →
      x ^ 4 + c * x ^ 2 - 1 ≠ 0 := by
    intro c r hr0 hxr hroot h
    have hprod := congrArg (fun t ↦ r ^ 2 * t) h
    rw [show r ^ 2 * (x ^ 4 + c * x ^ 2 - 1) = (x ^ 2 - r ^ 2) * (1 + r ^ 2 * x ^ 2) by
      linear_combination x ^ 2 * hroot, mul_zero] at hprod
    rcases mul_eq_zero.mp hprod with hxr2 | h3
    · have := (sq_eq_sq₀ (abs_nonneg x) hr0.le).mp (by simpa [sq_abs] using sub_eq_zero.mp hxr2)
      linarith
    · nlinarith [sq_nonneg (r * x)]
  have hx3_ne := hbiquad hz_pos hx dominantPoleZ_root
  have hx2_ne := hbiquad hu_pos hx_u secondaryPoleU_root
  rw [rational_partial_fraction_step1 x hx1m hx1p hx3_ne hx2_ne,
    rational_partial_fraction_step2 x hx3_ne h1z_ne h2z_ne h3z_ne,
    rational_partial_fraction_step3 x hx2_ne h1u_ne h2u_ne h3u_ne]
  convert htot using 1
  ring

private lemma fsm15WalkCount_le_pow (n : ℕ) : fsm15WalkCount n ≤ 36 * 8 ^ n := by
  have hmat : ∀ (k : ℕ) (i j : Fin 15), (transferMatrix15Nat ^ k) i j ≤ 8 ^ k := by
    intro k
    induction k with
    | zero =>
      intro i j
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> decide
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      calc ∑ l : Fin 15, (transferMatrix15Nat ^ k) i l * transferMatrix15Nat l j
          ≤ ∑ l : Fin 15, 8 ^ k * transferMatrix15Nat l j :=
            Finset.sum_le_sum fun l _ ↦ Nat.mul_le_mul_right _ (ih i l)
        _ = 8 ^ k * ∑ l : Fin 15, transferMatrix15Nat l j := by rw [← Finset.mul_sum]
        _ ≤ 8 ^ k * 8 := Nat.mul_le_mul_left _ (by fin_cases j <;> decide)
  cases n with
  | zero => simp
  | succ m =>
    rw [fsm15WalkCount_succ]
    have hpow_le : 8 ^ (m / 2) ≤ 8 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hbox : ∀ (S T : Finset (Fin 15)), S.card ≤ 4 → T.card ≤ 9 →
        ∑ i ∈ S, ∑ j ∈ T, (transferMatrix15Nat ^ (m / 2)) i j ≤ 36 * 8 ^ (m + 1) := by
      intro S T hS hT
      calc ∑ i ∈ S, ∑ j ∈ T, (transferMatrix15Nat ^ (m / 2)) i j
          ≤ ∑ _i ∈ S, ∑ _j ∈ T, 8 ^ (m / 2) :=
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ hmat _ _ _
        _ ≤ 4 * (9 * 8 ^ (m / 2)) := by
            simp only [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul hS (Nat.mul_le_mul_right _ hT)
        _ ≤ 36 * 8 ^ (m + 1) := by nlinarith
    split_ifs <;> exact hbox _ _ (by decide) (by decide)

private lemma hasSum_fsm15WalkCount_small {x : ℝ} (hx : |x| < 1 / 16) :
    HasSum (fun n : ℕ ↦ (fsm15WalkCount n : ℝ) * x ^ n)
      ((fsm15NumeratorPoly.map (algebraMap ℚ ℝ)).eval x /
        (gfDenominatorPoly.map (algebraMap ℚ ℝ)).eval x) := by
  have hsum_dom : Summable (fun n : ℕ ↦ (36 : ℝ) * (1 / 2 : ℝ) ^ n) :=
    ((hasSum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left 36).summable
  have hsumm : Summable (fun n : ℕ ↦ (fsm15WalkCount n : ℝ) * x ^ n) := by
    refine Summable.of_norm_bounded hsum_dom fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    have hb : (fsm15WalkCount n : ℝ) ≤ 36 * 8 ^ n := by exact_mod_cast fsm15WalkCount_le_pow n
    have hpow : (8 : ℝ) ^ n * |x| ^ n ≤ (1 / 2 : ℝ) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg x]) n
    nlinarith [pow_nonneg (abs_nonneg x) n]
  let F : ℝ := ∑' n : ℕ, (fsm15WalkCount n : ℝ) * x ^ n
  have hF : HasSum (fun n : ℕ ↦ (fsm15WalkCount n : ℝ) * x ^ n) F := hsumm.hasSum
  have hD_eval : (gfDenominatorPoly.map (algebraMap ℚ ℝ)).eval x =
      1 - x - 6 * x ^ 2 + 6 * x ^ 3 + 9 * x ^ 4 - 9 * x ^ 5 + x ^ 6 - x ^ 7 -
        4 * x ^ 8 + 4 * x ^ 9 - x ^ 10 + x ^ 11 := by
    rw [gfDenominatorPoly_expanded]
    simp
  have hN_eval : (fsm15NumeratorPoly.map (algebraMap ℚ ℝ)).eval x =
      x + 2 * x ^ 2 - 4 * x ^ 3 - 5 * x ^ 4 + 5 * x ^ 5 + 2 * x ^ 6 + x ^ 7 +
        4 * x ^ 8 - 4 * x ^ 9 + x ^ 10 - x ^ 11 := by
    rw [fsm15NumeratorPoly_expanded]
    simp
  have hz_gt : (1 / 16 : ℝ) < dominantPoleZ := by linarith [dominantPoleZ_bounds.1]
  have hD_ne : (gfDenominatorPoly.map (algebraMap ℚ ℝ)).eval x ≠ 0 :=
    gfDenominatorPoly_eval_ne_zero (lt_trans hx hz_gt)
  have hshift : ∀ d : ℕ,
      HasSum (fun n : ℕ ↦ (fsm15WalkCount (n - d) : ℝ) * (if d ≤ n then x ^ n else 0))
        (x ^ d * F) := fun d ↦ by
    have hpad := (hasSum_nat_add_iff d (f := fun n : ℕ ↦
      (fsm15WalkCount (n - d) : ℝ) * (if d ≤ n then x ^ n else 0))).mp (by
      rw [show (fun n : ℕ ↦ (fsm15WalkCount (n + d - d) : ℝ) *
        (if d ≤ n + d then x ^ (n + d) else 0)) =
        (fun n : ℕ ↦ x ^ d * ((fsm15WalkCount n : ℝ) * x ^ n)) by
          ext n
          simp only [Nat.add_sub_cancel, Nat.le_add_left, ↓reduceIte, pow_add]
          ring]
      exact hF.mul_left (x ^ d))
    rwa [Finset.sum_eq_zero fun i hi ↦ by
      simp [show ¬ d ≤ i by simp only [Finset.mem_range] at hi; omega], add_zero] at hpad
  have hcomb := (((((((((((hshift 0).add ((hshift 1).mul_left (-1))).add
    ((hshift 2).mul_left (-6))).add ((hshift 3).mul_left 6)).add
    ((hshift 4).mul_left 9)).add ((hshift 5).mul_left (-9))).add
    (hshift 6)).add ((hshift 7).mul_left (-1))).add
    ((hshift 8).mul_left (-4))).add ((hshift 9).mul_left 4)).add
    ((hshift 10).mul_left (-1))).add (hshift 11)
  have hsum_zero : ∀ n : ℕ, 12 ≤ n →
      ((fsm15WalkCount (n - 0) : ℝ) * (if 0 ≤ n then x ^ n else 0) +
      -1 * ((fsm15WalkCount (n - 1) : ℝ) * (if 1 ≤ n then x ^ n else 0)) +
      -6 * ((fsm15WalkCount (n - 2) : ℝ) * (if 2 ≤ n then x ^ n else 0)) +
      6 * ((fsm15WalkCount (n - 3) : ℝ) * (if 3 ≤ n then x ^ n else 0)) +
      9 * ((fsm15WalkCount (n - 4) : ℝ) * (if 4 ≤ n then x ^ n else 0)) +
      -9 * ((fsm15WalkCount (n - 5) : ℝ) * (if 5 ≤ n then x ^ n else 0)) +
      (fsm15WalkCount (n - 6) : ℝ) * (if 6 ≤ n then x ^ n else 0) +
      -1 * ((fsm15WalkCount (n - 7) : ℝ) * (if 7 ≤ n then x ^ n else 0)) +
      -4 * ((fsm15WalkCount (n - 8) : ℝ) * (if 8 ≤ n then x ^ n else 0)) +
      4 * ((fsm15WalkCount (n - 9) : ℝ) * (if 9 ≤ n then x ^ n else 0)) +
      -1 * ((fsm15WalkCount (n - 10) : ℝ) * (if 10 ≤ n then x ^ n else 0)) +
      (fsm15WalkCount (n - 11) : ℝ) * (if 11 ≤ n then x ^ n else 0)) = 0 := by
    intro n hn
    simp only [Nat.sub_zero, zero_le, ↓reduceIte, show 1 ≤ n by omega, show 2 ≤ n by omega,
      show 3 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega,
      show 7 ≤ n by omega, show 8 ≤ n by omega, show 9 ≤ n by omega, show 10 ≤ n by omega,
      show 11 ≤ n by omega]
    have hrec : ((fsm15WalkCount n : ℝ) - fsm15WalkCount (n - 1) -
        6 * fsm15WalkCount (n - 2) + 6 * fsm15WalkCount (n - 3) +
        9 * fsm15WalkCount (n - 4) - 9 * fsm15WalkCount (n - 5) +
        fsm15WalkCount (n - 6) - fsm15WalkCount (n - 7) -
        4 * fsm15WalkCount (n - 8) + 4 * fsm15WalkCount (n - 9) -
        fsm15WalkCount (n - 10) + fsm15WalkCount (n - 11)) = 0 := by
      exact_mod_cast fsm15WalkCount_linear_recurrence n hn
    linear_combination x ^ n * hrec
  have hfin : (gfDenominatorPoly.map (algebraMap ℚ ℝ)).eval x * F =
      (fsm15NumeratorPoly.map (algebraMap ℚ ℝ)).eval x := by
    have hlim := hcomb.tsum_eq
    rw [tsum_eq_sum (s := Finset.range 12) (fun n hn ↦ hsum_zero n (by
      simp only [Finset.mem_range] at hn; omega))] at hlim
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := fsm15WalkCount_initial_values
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte, fsm15WalkCount_zero, CharP.cast_eq_zero,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, Nat.cast_ofNat, Nat.cast_one] at hlim
    rw [hD_eval, hN_eval]
    linarith
  rwa [← eq_div_of_mul_eq hD_ne (by rw [mul_comm]; exact hfin)]

private lemma summable_abs_half_of_summable {h : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hs : Summable (fun n : ℕ ↦ h n * ((3 / 4 : ℝ) * r) ^ n)) :
    Summable (fun n : ℕ ↦ |h n| * (r / 2) ^ n) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs.tendsto_atTop_zero 1 zero_lt_one
  rw [← summable_nat_add_iff N]
  have hgeom : Summable (fun k : ℕ ↦ (2 / 3 : ℝ) ^ (k + N)) :=
    ((hasSum_geometric_of_abs_lt_one (by norm_num : |(2 / 3 : ℝ)| < 1)).summable).comp_injective
      (add_left_injective N)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeom
  have hk := hN (k + N) (Nat.le_add_left N k)
  rw [Real.dist_eq, sub_zero, abs_mul, abs_pow,
    abs_of_pos (show (0 : ℝ) < (3 / 4 : ℝ) * r by positivity)] at hk
  rw [show (r / 2) ^ (k + N) = ((3 / 4 : ℝ) * r) ^ (k + N) * (2 / 3 : ℝ) ^ (k + N) by
    rw [← mul_pow]; congr 1; ring, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hk.le

private lemma summable_shifted_poly {h : ℕ → ℝ} {x : ℝ} (hx0 : 0 < x)
    (hs : Summable (fun n : ℕ ↦ h n * x ^ n)) (n : ℕ) :
    Summable (fun m : ℕ ↦ h (n + m) * x ^ m) := by
  convert ((summable_nat_add_iff n).mpr hs).mul_right (x ^ n)⁻¹ using 1
  ext m
  rw [show h (n + m) * x ^ m = h (n + m) * x ^ m * (x ^ n * (x ^ n)⁻¹) by
    rw [mul_inv_cancel₀ (pow_ne_zero n hx0.ne'), mul_one], Nat.add_comm n m, pow_add]
  ring

private lemma summable_shifted_tail {h : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hs : Summable (fun n : ℕ ↦ |h n| * (r / 2) ^ n)) (n : ℕ) :
    Summable (fun m : ℕ ↦ |h (n + (m + 1))| * (r / 2) ^ m) := by
  convert ((summable_nat_add_iff (n + 1)).mpr hs).mul_right ((r / 2) ^ (n + 1))⁻¹ using 1
  ext m
  rw [show |h (n + (m + 1))| * (r / 2) ^ m = |h (n + (m + 1))| * (r / 2) ^ m *
    ((r / 2) ^ (n + 1) * ((r / 2) ^ (n + 1))⁻¹) by
      rw [mul_inv_cancel₀ (pow_ne_zero _ (half_pos hr).ne'), mul_one],
    show n + (m + 1) = m + (n + 1) by omega, pow_add]
  ring

private lemma summable_tail_bound {h : ℕ → ℝ} {r x : ℝ}
    (hs : Summable (fun m : ℕ ↦ |h (m + 1)| * (r / 2) ^ m))
    (hx_pos : 0 < x) (hx_le : x ≤ r / 2) :
    |∑' m : ℕ, h (m + 1) * x ^ (m + 1)| ≤ x * (∑' m : ℕ, |h (m + 1)| * (r / 2) ^ m) := by
  rw [show (fun m : ℕ ↦ h (m + 1) * x ^ (m + 1)) =
    (fun m : ℕ ↦ x * (h (m + 1) * x ^ m)) by ext m; rw [pow_succ]; ring,
    tsum_mul_left, abs_mul, abs_of_pos hx_pos]
  refine mul_le_mul_of_nonneg_left ?_ hx_pos.le
  have hle : ∀ m : ℕ, ‖h (m + 1) * x ^ m‖ ≤ |h (m + 1)| * (r / 2) ^ m := fun m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx_pos]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx_pos.le hx_le m) (abs_nonneg _)
  have hnorm : Summable (fun m : ℕ ↦ ‖h (m + 1) * x ^ m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hs
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hle hs)

private lemma powerSeries_coeff_unique {f g : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ x : ℝ, |x| < r → Summable (fun n : ℕ ↦ f n * x ^ n))
    (hg : ∀ x : ℝ, |x| < r → Summable (fun n : ℕ ↦ g n * x ^ n))
    (heq : ∀ x : ℝ, |x| < r → (∑' n : ℕ, f n * x ^ n) = (∑' n : ℕ, g n * x ^ n)) :
    ∀ n : ℕ, f n = g n := by
  have hr34 : |(3 / 4 : ℝ) * r| < r := by rw [abs_of_pos (by positivity)]; linarith
  have hf_abs := summable_abs_half_of_summable hr (hf _ hr34)
  have hg_abs := summable_abs_half_of_summable hr (hg _ hr34)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hshift_eq : ∀ x : ℝ, 0 < x → |x| < r →
        (∑' m : ℕ, f (n + m) * x ^ m) = (∑' m : ℕ, g (n + m) * x ^ m) := by
      intro x hx0 hxr
      have hfx := (hf x hxr).hasSum
      have hgx := (hg x hxr).hasSum
      have hfx_s := ((hasSum_nat_add_iff n (f := fun k ↦ f k * x ^ k)).mp
        ((summable_nat_add_iff n).mpr (hf x hxr)).hasSum).unique hfx
      have hgx_s := ((hasSum_nat_add_iff n (f := fun k ↦ g k * x ^ k)).mp
        ((summable_nat_add_iff n).mpr (hg x hxr)).hasSum).unique hgx
      have hsum_init : ∑ k ∈ Finset.range n, f k * x ^ k = ∑ k ∈ Finset.range n, g k * x ^ k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]
      have htail_eq : (∑' m : ℕ, f (m + n) * x ^ (m + n)) =
          (∑' m : ℕ, g (m + n) * x ^ (m + n)) := by linarith [heq x hxr]
      have hre : ∀ (u : ℕ → ℝ), (∑' m : ℕ, u (n + m) * x ^ m) =
          (∑' m : ℕ, u (m + n) * x ^ (m + n)) * (x ^ n)⁻¹ := fun u ↦ by
        rw [← tsum_mul_right]
        congr 1
        ext m
        rw [show u (n + m) * x ^ m = u (n + m) * x ^ m * (x ^ n * (x ^ n)⁻¹) by
          rw [mul_inv_cancel₀ (pow_ne_zero n hx0.ne'), mul_one], Nat.add_comm n m, pow_add]
        ring
      rw [hre f, hre g, htail_eq]
    have hsf1 := summable_shifted_tail hr hf_abs n
    have hsg1 := summable_shifted_tail hr hg_abs n
    let Mf : ℝ := ∑' m : ℕ, |f (n + (m + 1))| * (r / 2) ^ m
    let Mg : ℝ := ∑' m : ℕ, |g (n + (m + 1))| * (r / 2) ^ m
    have hMf_nn : 0 ≤ Mf := tsum_nonneg fun _ ↦ by positivity
    have hMg_nn : 0 ≤ Mg := tsum_nonneg fun _ ↦ by positivity
    have hbound_diff : ∀ x : ℝ, 0 < x → x ≤ r / 2 → |f n - g n| ≤ x * (Mf + Mg) := by
      intro x hx_pos hx_le
      have hxr : |x| < r := by rw [abs_of_pos hx_pos]; linarith
      have hsplit_f := (summable_shifted_poly hx_pos (hf x hxr) n).tsum_eq_zero_add
      have hsplit_g := (summable_shifted_poly hx_pos (hg x hxr) n).tsum_eq_zero_add
      rw [hshift_eq x hx_pos hxr, hsplit_g] at hsplit_f
      simp only [Nat.add_zero, pow_zero, mul_one] at hsplit_f
      have htf := summable_tail_bound (h := fun m ↦ f (n + m)) hsf1 hx_pos hx_le
      have htg := summable_tail_bound (h := fun m ↦ g (n + m)) hsg1 hx_pos hx_le
      rw [show f n - g n = (∑' m : ℕ, g (n + (m + 1)) * x ^ (m + 1)) -
        (∑' m : ℕ, f (n + (m + 1)) * x ^ (m + 1)) by linarith]
      exact (abs_sub _ _).trans (by linarith)
    by_contra hne
    have hpos : 0 < |f n - g n| := abs_pos.mpr (sub_ne_zero.mpr hne)
    let δ : ℝ := min (r / 2) (|f n - g n| / (2 * (Mf + Mg) + 1))
    have hδ_pos : 0 < δ := lt_min (half_pos hr) (div_pos hpos (by linarith))
    have hb1 := hbound_diff δ hδ_pos (min_le_left _ _)
    have hb2 : δ * (2 * (Mf + Mg) + 1) ≤ |f n - g n| :=
      (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    nlinarith

private lemma fsm15WalkCount_eq_closedFormWalkCoeff (n : ℕ) :
    (fsm15WalkCount n : ℝ) = closedFormWalkCoeff n := by
  have hz_gt : (1 / 16 : ℝ) < dominantPoleZ := by linarith [dominantPoleZ_bounds.1]
  refine powerSeries_coeff_unique (r := 1 / 16) (by norm_num)
    (fun _ hx ↦ (hasSum_fsm15WalkCount_small hx).summable)
    (fun _ hx ↦ (hasSum_closedFormWalkCoeff (lt_trans hx hz_gt)).summable) (fun x hx ↦ ?_) n
  rw [(hasSum_fsm15WalkCount_small hx).tsum_eq,
    (hasSum_closedFormWalkCoeff (lt_trans hx hz_gt)).tsum_eq]

end PartialFractionsAndPowerSeries

section MainAnalyticAndAsymptoticTheorems

/-- Analytic series convergence of the ordinary generating function for the $15$-state walk
count `fsm15WalkCount` inside the radius of convergence $|x| < z$. -/
theorem hasSum_fsm15WalkCount (x : ℝ) (hx : |x| < dominantPoleZ) :
    HasSum (fun n : ℕ ↦ (fsm15WalkCount n : ℝ) * x ^ n)
      ((fsm15NumeratorPoly.map (algebraMap ℚ ℝ)).eval x /
        (gfDenominatorPoly.map (algebraMap ℚ ℝ)).eval x) := by
  rw [show (fun n : ℕ ↦ (fsm15WalkCount n : ℝ) * x ^ n) =
    (fun n : ℕ ↦ closedFormWalkCoeff n * x ^ n) by
      ext n; rw [fsm15WalkCount_eq_closedFormWalkCoeff]]
  exact hasSum_closedFormWalkCoeff hx

/-- Analytic series convergence of the ordinary generating function for `fsm15SubCount` inside
the radius of convergence $|x| < z$ (`decoupage.tex`, lines 218–225 and 566–577). -/
theorem hasSum_fsm15SubCount (x : ℝ) (hx : |x| < dominantPoleZ) :
    HasSum (fun n : ℕ ↦ (fsm15SubCount n : ℝ) * x ^ n)
      ((gfNumeratorPoly.map (algebraMap ℚ ℝ)).eval x /
        (gfDenominatorPoly.map (algebraMap ℚ ℝ)).eval x) := by
  have hwalk := hasSum_fsm15WalkCount x hx
  have h4 : HasSum (fun n : ℕ ↦ if n = 4 then (6 : ℝ) * x ^ 4 else 0) (6 * x ^ 4) :=
    hasSum_ite_eq 4 (6 * x ^ 4)
  have hsub := hwalk.sub h4
  have hfun : (fun n : ℕ ↦
      (fsm15WalkCount n : ℝ) * x ^ n - (if n = 4 then (6 : ℝ) * x ^ 4 else 0)) =
      fun n : ℕ ↦ (fsm15SubCount n : ℝ) * x ^ n := by
    ext n
    by_cases hn : n = 4
    · subst hn
      have hw4 : fsm15WalkCount 4 = 12 := fsm15WalkCount_initial_values.2.2.2.1
      simp only [↓reduceIte, fsm15SubCount_four, hw4]
      ring
    · simp only [hn, ↓reduceIte, sub_zero, fsm15SubCount_eq_of_ne hn]
  have hD_ne := gfDenominatorPoly_eval_ne_zero hx
  have hnum_rel : (fsm15NumeratorPoly.map (algebraMap ℚ ℝ)).eval x -
      6 * x ^ 4 * (gfDenominatorPoly.map (algebraMap ℚ ℝ)).eval x =
      (gfNumeratorPoly.map (algebraMap ℚ ℝ)).eval x := by
    have hpoly := congrArg (fun p : Polynomial ℚ ↦ (p.map (algebraMap ℚ ℝ)).eval x)
      fsm15NumeratorPoly_sub_six_mul
    simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow] using hpoly
  have hval : (fsm15NumeratorPoly.map (algebraMap ℚ ℝ)).eval x /
      (gfDenominatorPoly.map (algebraMap ℚ ℝ)).eval x - 6 * x ^ 4 =
      (gfNumeratorPoly.map (algebraMap ℚ ℝ)).eval x /
        (gfDenominatorPoly.map (algebraMap ℚ ℝ)).eval x := by
    rw [div_sub' hD_ne, mul_comm _ (6 * x ^ 4), hnum_rel]
  rwa [hfun, hval] at hsub

/-- Asymptotic formula for `fsm15WalkCount`:
$\lim_{n \to \infty} \frac{\mathrm{fsm15WalkCount}(n)}{c_- (-z)^{-n} + c_+ z^{-n}} = 1$. -/
theorem fsm15WalkCount_asymptotic_tendsto :
    Tendsto (fun n : ℕ ↦
      (fsm15WalkCount n : ℝ) /
        (asymptoticCoeffMinus * (-dominantPoleZ)⁻¹ ^ n +
          asymptoticCoeffPlus * dominantPoleZ⁻¹ ^ n))
      atTop (nhds 1) := by
  let z := dominantPoleZ
  let u := secondaryPoleU
  let cp := asymptoticCoeffPlus
  let cm := asymptoticCoeffMinus
  have hz_pos : 0 < z := dominantPoleZ_pos
  have hu_pos : 0 < u := secondaryPoleU_pos
  have hz_lt1 : z < 1 := by linarith [dominantPoleZ_bounds.2]
  have hu_lt1 : u < 1 := by linarith [secondaryPoleU_bounds.2]
  have hz_lt_u : z < u := by linarith [dominantPoleZ_bounds.2, secondaryPoleU_bounds.1]
  have hcp_lo : 1.78 < cp := by dsimp [cp]; linarith [asymptoticCoeffPlus_bounds.1]
  have hcm_abs : |cm| < 0.2 := by
    obtain ⟨hcmlo, hcmhi⟩ := asymptoticCoeffMinus_bounds
    dsimp [cm]
    rw [abs_lt]
    constructor <;> linarith
  have hlead_lower : ∀ n : ℕ, 1.5 * z⁻¹ ^ n ≤ cm * (-z)⁻¹ ^ n + cp * z⁻¹ ^ n := by
    intro n
    rw [show (-z)⁻¹ ^ n = (-1 : ℝ) ^ n * z⁻¹ ^ n by rw [inv_neg, neg_eq_neg_one_mul, mul_pow]]
    have hcm_bound : -0.2 ≤ cm * (-1 : ℝ) ^ n := by
      rcases neg_one_pow_eq_or ℝ n with h1 | hm1
      · rw [h1, mul_one]; linarith [abs_lt.mp hcm_abs]
      · rw [hm1, mul_neg_one]; linarith [abs_lt.mp hcm_abs]
    have hpow_pos : 0 < z⁻¹ ^ n := pow_pos (inv_pos.mpr hz_pos) n
    calc 1.5 * z⁻¹ ^ n ≤ (cm * (-1 : ℝ) ^ n + cp) * z⁻¹ ^ n := by nlinarith
      _ = _ := by ring
  let Cq : ℝ := |alpha3| + |beta3| + |alpha2| + |beta2|
  have hCq_nn : 0 ≤ Cq := by positivity
  have hquad_le : ∀ (a b r : ℝ), 0 < r → r < 1 → ∀ n : ℕ, |quadTerm a b r n| ≤ |a| + |b| := by
    intro a b r hr0 hr1 n
    have h1 : (r ^ 2) ^ (n / 2) ≤ 1 := pow_le_one₀ (sq_nonneg _) (by nlinarith)
    dsimp [quadTerm]
    split_ifs <;>
      · rw [abs_mul, abs_pow, abs_neg, abs_sq]
        nlinarith [abs_nonneg a, abs_nonneg b]
  have herr_bound : ∀ n : ℕ,
      |(fsm15WalkCount n : ℝ) / (cm * (-z)⁻¹ ^ n + cp * z⁻¹ ^ n) - 1| ≤
      (1 / 1.5) * (((n : ℝ) + 2) * z ^ n +
        (|dPlus| + |dMinus|) * (u⁻¹ * z) ^ n + Cq * z ^ n) := by
    intro n
    have hlead_pos : 0 < cm * (-z)⁻¹ ^ n + cp * z⁻¹ ^ n :=
      lt_of_lt_of_le (by positivity) (hlead_lower n)
    rw [div_sub_one hlead_pos.ne', abs_div, abs_of_pos hlead_pos,
      show (fsm15WalkCount n : ℝ) - (cm * (-z)⁻¹ ^ n + cp * z⁻¹ ^ n) =
        (-(if n = 0 then (1 : ℝ) else 0) +
          ((6 * (n : ℝ) + 17) / 36 + (1 / 4 : ℝ) * (-1 : ℝ) ^ n)) +
        (dPlus * u⁻¹ ^ n + dMinus * (-u)⁻¹ ^ n) +
        (quadTerm alpha3 beta3 z n + quadTerm alpha2 beta2 u n) by
          rw [fsm15WalkCount_eq_closedFormWalkCoeff]
          dsimp [closedFormWalkCoeff, z, u, cp, cm]
          ring]
    have hlin_abs : |-(if n = 0 then (1 : ℝ) else 0) +
        ((6 * (n : ℝ) + 17) / 36 + (1 / 4 : ℝ) * (-1 : ℝ) ^ n)| ≤ (n : ℝ) + 2 := by
      have h1_le : |-(if n = 0 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      have hpow_le : |(1 / 4 : ℝ) * (-1 : ℝ) ^ n| ≤ 1 / 4 := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos (by norm_num)]
      have hlin_le : |(6 * (n : ℝ) + 17) / 36| ≤ (n : ℝ) + 1 / 2 := by
        rw [abs_of_nonneg (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have htri := (abs_add_le _ _).trans (add_le_add h1_le
        ((abs_add_le _ _).trans (add_le_add hlin_le hpow_le)))
      linarith
    have hd_abs : |dPlus * u⁻¹ ^ n + dMinus * (-u)⁻¹ ^ n| ≤ (|dPlus| + |dMinus|) * u⁻¹ ^ n :=
      (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_inv, abs_inv, abs_neg, abs_of_pos hu_pos]
        ring)
    have hq_abs : |quadTerm alpha3 beta3 z n + quadTerm alpha2 beta2 u n| ≤ Cq :=
      (abs_add_le _ _).trans (by
        have := add_le_add (hquad_le alpha3 beta3 z hz_pos hz_lt1 n)
          (hquad_le alpha2 beta2 u hu_pos hu_lt1 n)
        dsimp [Cq] at *
        linarith)
    have hnum_abs : |(-(if n = 0 then (1 : ℝ) else 0) +
        ((6 * (n : ℝ) + 17) / 36 + (1 / 4 : ℝ) * (-1 : ℝ) ^ n)) +
        (dPlus * u⁻¹ ^ n + dMinus * (-u)⁻¹ ^ n) +
        (quadTerm alpha3 beta3 z n + quadTerm alpha2 beta2 u n)| ≤
        ((n : ℝ) + 2) + (|dPlus| + |dMinus|) * u⁻¹ ^ n + Cq := by
      linarith [abs_add_le
          ((-(if n = 0 then (1 : ℝ) else 0) +
            ((6 * (n : ℝ) + 17) / 36 + (1 / 4 : ℝ) * (-1 : ℝ) ^ n)) +
          (dPlus * u⁻¹ ^ n + dMinus * (-u)⁻¹ ^ n))
          (quadTerm alpha3 beta3 z n + quadTerm alpha2 beta2 u n),
        abs_add_le
          (-(if n = 0 then (1 : ℝ) else 0) +
            ((6 * (n : ℝ) + 17) / 36 + (1 / 4 : ℝ) * (-1 : ℝ) ^ n))
          (dPlus * u⁻¹ ^ n + dMinus * (-u)⁻¹ ^ n)]
    calc _ ≤ (((n : ℝ) + 2) + (|dPlus| + |dMinus|) * u⁻¹ ^ n + Cq) / (1.5 * z⁻¹ ^ n) :=
          div_le_div₀ (by positivity) hnum_abs (by positivity) (hlead_lower n)
      _ = _ := by
          rw [div_eq_mul_inv, mul_inv, show (z⁻¹ ^ n)⁻¹ = z ^ n by rw [← inv_pow, inv_inv],
            mul_pow]
          ring
  have ht1 := tendsto_self_mul_const_pow_of_lt_one hz_pos.le hz_lt1
  have ht2 := tendsto_pow_atTop_nhds_zero_of_lt_one hz_pos.le hz_lt1
  have ht3 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (by rw [inv_mul_lt_one₀ hu_pos]; exact hz_lt_u : u⁻¹ * z < 1)
  have hbound_tendsto : Tendsto (fun n : ℕ ↦ (1 / 1.5) * (((n : ℝ) + 2) * z ^ n +
      (|dPlus| + |dMinus|) * (u⁻¹ * z) ^ n + Cq * z ^ n)) atTop (nhds 0) := by
    rw [show (0 : ℝ) = (1 / 1.5 : ℝ) * ((0 + 2 * 0) + (|dPlus| + |dMinus|) * 0 + Cq * 0) by
      ring]
    exact Tendsto.const_mul (1 / 1.5) (Tendsto.add (Tendsto.add
      (by simpa [add_mul] using ht1.add (ht2.const_mul 2)) (ht3.const_mul _)) (ht2.const_mul Cq))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ by rw [Real.norm_eq_abs]; exact herr_bound n) hbound_tendsto

/-- Asymptotic formula (`decoupage.tex`, lines 226–229 and 578–583):
$\lim_{n \to \infty} \frac{\mathrm{fsm15SubCount}(n)}{c_- (-z)^{-n} + c_+ z^{-n}} = 1$. -/
theorem fsm15SubCount_asymptotic_tendsto :
    Tendsto (fun n : ℕ ↦
      (fsm15SubCount n : ℝ) /
        (asymptoticCoeffMinus * (-dominantPoleZ)⁻¹ ^ n +
          asymptoticCoeffPlus * dominantPoleZ⁻¹ ^ n))
      atTop (nhds 1) := by
  refine fsm15WalkCount_asymptotic_tendsto.congr' ?_
  rw [EventuallyEq, eventually_atTop]
  exact ⟨5, fun n hn ↦ by rw [fsm15SubCount_eq_of_ne (by omega)]⟩

end MainAnalyticAndAsymptoticTheorems

end Papers.arxiv_2510_16153
