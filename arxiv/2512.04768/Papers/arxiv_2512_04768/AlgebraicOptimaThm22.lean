module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Aahmed, Partha Pratim Roy,
   "Bohr-Rogosinski Inequalities for bounded analytic functions", arXiv:2512.04768,
   https://arxiv.org/abs/2512.04768. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04768.AlgebraicOptimaBase

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Optima and Majorant Calculus for Theorem 2.2

This module establishes the degree-$12$ stationary optimization, majorant monotonicity, sharp
upper bound on $[0, 1] \times [0, r_0]$, equality at $(a_{**}, r_0)$, and errata witnesses for
Theorem 2.2 under standard Lean axioms, building on `AlgebraicOptimaBase`.

## Main declarations

- `polyE1`, `polyE2`, `polyE3`, `psiTwoStar`: Theorem 2.2 polynomials and $\Psi_2^*(t) = 0$.
- `strictAntiOn_psiTwoStar`, `existsUnique_root_psiTwoStar_Ioo`, `bohrRogosinskiPseudoAreaRoot`,
  `bohrRogosinskiPseudoAreaRoot_mem_Ioo`, `psiTwoStar_bohrRogosinskiPseudoAreaRoot`,
  `bohrRogosinskiPseudoAreaRoot_bounds`: unique root $a_{**} \in (0.565671, 0.565672)$.
- `bohrRogosinskiPseudoAreaMu`, `bohrRogosinskiPseudoAreaMu_def`,
  `bohrRogosinskiPseudoAreaMu_bounds`, `bohrRogosinskiPseudoAreaMu_pos`:
  $\mu \in (16.0824, 16.0825)$.
- `pseudoAreaMajorant`, `pseudoAreaMajorant_def`, `pseudoAreaMajorant_mono_radius`,
  `pseudoAreaMajorant_at_sharpRadius`, `polyE3_nonneg_of_mem_Icc`, `pseudoAreaMajorant_le_one`,
  `pseudoAreaMajorant_bohrRogosinskiPseudoAreaRoot_eq_one`,
  `one_lt_pseudoAreaMajorant_bohrRogosinskiPseudoAreaRoot_of_gt`: majorant bound
  $\mathcal{J}_f^*(r) \le 1$ on $[0, 1] \times [0, r_0]$, attainment, and excess for $\mu' > \mu$.
- `psiTwoStarPrinted`, `psiTwoStarPrinted_def`, `strictAntiOn_psiTwoStarPrinted`,
  `existsUnique_root_psiTwoStarPrinted_Ioo`, `bohrRogosinskiPseudoAreaRootPrinted`,
  `printed_mu_lt_eight`, `pseudoAreaMajorant_printed_lt_one`, `polyE3_at_zero_lt`: Theorem 2.2
  errata witnesses.

## Source correspondence & errata

In `Paper-10-Ahamed-Roy-04-12-2025.tex` (`arXiv:2512.04768v1`), Section 2: `\label{e-3.2}`
misprints the $t^2$ coefficient of
$\Psi_2^*(t)$ as $-32(-129741581 + 314668555\sqrt{17})$ instead of
$-32(-1297411581 + 314668555\sqrt{17})$, shifting the root into $(0, 1 / 2000)$, lowering $\mu$
below $8$ (`printed_mu_lt_eight`), and keeping the majorant below $1$
(`pseudoAreaMajorant_printed_lt_one`). The proof denominator omits $(5 - 3\sqrt{17})^2$ and writes
$(8 + (-13 + 3\sqrt{17})a^2)^4$ for $(8 + (3\sqrt{17} - 13)a^4)^2$, `\label{ee-2.8}` misprints
$Q_0, Q_2, \dots, Q_9$ as $Q_1$, and $E_3(0) < 3052$ refutes $4287.01$ (`polyE3_at_zero_lt`).
-/

public section

open Set

namespace Papers.arxiv_2512_04768

/-! ### Theorem 2.2 Algebraic Polynomials, Stationary Root, and Optimal Weight -/

/-- Numerator polynomial $E_1(a)$ for the stationary condition in Theorem 2.2. -/
noncomputable def polyE1 (a : ℝ) : ℝ :=
  let s := Real.sqrt 17
  (321568 - 77024 * s) + 8 * (-1166421 + 282995 * s) * a +
    (2287452 - 554244 * s) * a ^ 2 + 16 * (-974531 + 236341 * s) * a ^ 3 -
    40 * (-181177 + 43951 * s) * a ^ 4 + (88788654 - 21534594 * s) * a ^ 5 +
    7 * (-2416805 + 586147 * s) * a ^ 6 + 32 * (-3664887 + 888865 * s) * a ^ 7 +
    36 * (-1952633 + 473583 * s) * a ^ 8

/-- Evaluation formula for `polyE1`. -/
@[simp]
theorem polyE1_apply (a : ℝ) :
    polyE1 a =
      (321568 - 77024 * Real.sqrt 17) + 8 * (-1166421 + 282995 * Real.sqrt 17) * a +
        (2287452 - 554244 * Real.sqrt 17) * a ^ 2 +
        16 * (-974531 + 236341 * Real.sqrt 17) * a ^ 3 -
        40 * (-181177 + 43951 * Real.sqrt 17) * a ^ 4 +
        (88788654 - 21534594 * Real.sqrt 17) * a ^ 5 +
        7 * (-2416805 + 586147 * Real.sqrt 17) * a ^ 6 +
        32 * (-3664887 + 888865 * Real.sqrt 17) * a ^ 7 +
        36 * (-1952633 + 473583 * Real.sqrt 17) * a ^ 8 := by
  rfl

/-- Denominator polynomial $E_2(a)$ for the stationary condition in Theorem 2.2. -/
noncomputable def polyE2 (a : ℝ) : ℝ :=
  let s := Real.sqrt 17
  8 * (-251 + 61 * s) + (-33442 + 8110 * s) * a -
    3 * (-36847 + 8937 * s) * a ^ 2 + 7 * (-11351 + 2753 * s) * a ^ 3

/-- Evaluation formula for `polyE2`. -/
@[simp]
theorem polyE2_apply (a : ℝ) :
    polyE2 a =
      8 * (-251 + 61 * Real.sqrt 17) + (-33442 + 8110 * Real.sqrt 17) * a -
        3 * (-36847 + 8937 * Real.sqrt 17) * a ^ 2 +
        7 * (-11351 + 2753 * Real.sqrt 17) * a ^ 3 := by
  rfl

/-- Majorant numerator polynomial $E_3(\mu, a)$ in Theorem 2.2. -/
noncomputable def polyE3 (mu a : ℝ) : ℝ :=
  let s := Real.sqrt 17
  (2689648 - 651024 * s) + (321568 - 77024 * s) * a +
    4 * (-1166421 + 282995 * s) * a ^ 2 + (762484 - 184748 * s) * a ^ 3 +
    4 * (-974531 + 236341 * s) * a ^ 4 - 8 * (-181177 + 43951 * s) * a ^ 5 +
    (14798109 - 3589099 * s) * a ^ 6 + (-2416805 + 586147 * s) * a ^ 7 +
    4 * (-3664887 + 888865 * s) * a ^ 8 + 4 * (-1952633 + 473583 * s) * a ^ 9 -
    128 * mu * (1 - a) * (1 + a) ^ 4 * polyL a

/-- Evaluation formula for `polyE3`. -/
@[simp]
theorem polyE3_apply (mu a : ℝ) :
    polyE3 mu a =
      (2689648 - 651024 * Real.sqrt 17) + (321568 - 77024 * Real.sqrt 17) * a +
        4 * (-1166421 + 282995 * Real.sqrt 17) * a ^ 2 +
        (762484 - 184748 * Real.sqrt 17) * a ^ 3 +
        4 * (-974531 + 236341 * Real.sqrt 17) * a ^ 4 -
        8 * (-181177 + 43951 * Real.sqrt 17) * a ^ 5 +
        (14798109 - 3589099 * Real.sqrt 17) * a ^ 6 +
        (-2416805 + 586147 * Real.sqrt 17) * a ^ 7 +
        4 * (-3664887 + 888865 * Real.sqrt 17) * a ^ 8 +
        4 * (-1952633 + 473583 * Real.sqrt 17) * a ^ 9 -
        128 * mu * (1 - a) * (1 + a) ^ 4 * polyL a := by
  rfl

/-- Corrected degree-$12$ stationary equation polynomial $\Psi_2^*(t)$ in Theorem 2.2. -/
noncomputable def psiTwoStar (t : ℝ) : ℝ :=
  let s := Real.sqrt 17
  128 * (-12782703 + 3100265 * s) + 64 * (-207084487 + 50225361 * s) * t -
    32 * (-1297411581 + 314668555 * s) * t ^ 2 + (32440299472 - 7867928752 * s) * t ^ 3 +
    16 * (-10605671261 + 2572253099 * s) * t ^ 4 + (85784031284 - 20805683692 * s) * t ^ 5 +
    (197798732932 - 47973239324 * s) * t ^ 6 + (-193832516055 + 47011290433 * s) * t ^ 7 +
    (-132672807253 + 32177882227 * s) * t ^ 8 + (75432873692 - 18295159172 * s) * t ^ 9 +
    (170513297282 - 41355549134 * s) * t ^ 10 + (-33414320906 + 8104163206 * s) * t ^ 11 +
    2 * (-22164247583 + 5375619641 * s) * t ^ 12

/-- Evaluation formula for `psiTwoStar`. -/
@[simp]
theorem psiTwoStar_apply (t : ℝ) :
    psiTwoStar t =
      128 * (-12782703 + 3100265 * Real.sqrt 17) +
        64 * (-207084487 + 50225361 * Real.sqrt 17) * t -
        32 * (-1297411581 + 314668555 * Real.sqrt 17) * t ^ 2 +
        (32440299472 - 7867928752 * Real.sqrt 17) * t ^ 3 +
        16 * (-10605671261 + 2572253099 * Real.sqrt 17) * t ^ 4 +
        (85784031284 - 20805683692 * Real.sqrt 17) * t ^ 5 +
        (197798732932 - 47973239324 * Real.sqrt 17) * t ^ 6 +
        (-193832516055 + 47011290433 * Real.sqrt 17) * t ^ 7 +
        (-132672807253 + 32177882227 * Real.sqrt 17) * t ^ 8 +
        (75432873692 - 18295159172 * Real.sqrt 17) * t ^ 9 +
        (170513297282 - 41355549134 * Real.sqrt 17) * t ^ 10 +
        (-33414320906 + 8104163206 * Real.sqrt 17) * t ^ 11 +
        2 * (-22164247583 + 5375619641 * Real.sqrt 17) * t ^ 12 := by
  rfl

private noncomputable def psiTwoStarDeriv (t : ℝ) : ℝ :=
  let s := Real.sqrt 17
  64 * (-207084487 + 50225361 * s) - 64 * (-1297411581 + 314668555 * s) * t +
    3 * (32440299472 - 7867928752 * s) * t ^ 2 + 64 * (-10605671261 + 2572253099 * s) * t ^ 3 +
    5 * (85784031284 - 20805683692 * s) * t ^ 4 + 6 * (197798732932 - 47973239324 * s) * t ^ 5 +
    7 * (-193832516055 + 47011290433 * s) * t ^ 6 + 8 * (-132672807253 + 32177882227 * s) * t ^ 7 +
    9 * (75432873692 - 18295159172 * s) * t ^ 8 + 10 * (170513297282 - 41355549134 * s) * t ^ 9 +
    11 * (-33414320906 + 8104163206 * s) * t ^ 10 + 24 * (-22164247583 + 5375619641 * s) * t ^ 11

private lemma hasDerivAt_psiTwoStar (t : ℝ) :
    HasDerivAt psiTwoStar (psiTwoStarDeriv t) t := by
  let s := Real.sqrt 17
  convert hasDerivAt_poly12
    (128 * (-12782703 + 3100265 * s)) (64 * (-207084487 + 50225361 * s))
    (-(32 * (-1297411581 + 314668555 * s))) (32440299472 - 7867928752 * s)
    (16 * (-10605671261 + 2572253099 * s)) (85784031284 - 20805683692 * s)
    (197798732932 - 47973239324 * s) (-193832516055 + 47011290433 * s)
    (-132672807253 + 32177882227 * s) (75432873692 - 18295159172 * s)
    (170513297282 - 41355549134 * s) (-33414320906 + 8104163206 * s)
    (2 * (-22164247583 + 5375619641 * s)) t using 1
  · ext u; dsimp only [psiTwoStar]; ring
  · dsimp only [psiTwoStarDeriv]; ring

private lemma psiTwoStarDeriv_neg {t : ℝ} (ht : 0 ≤ t) : psiTwoStarDeriv t < 0 := by
  dsimp only [psiTwoStarDeriv]
  obtain ⟨hlo, hhi⟩ := sqrt17_bounds
  have hm {c : ℝ} (hc : c ≤ 0) (k : ℕ) : c * t ^ k ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc (pow_nonneg ht k)
  have hc0 : 64 * (-207084487 + 50225361 * Real.sqrt 17) < 0 := by linarith
  have h1 := hm (show -64 * (-1297411581 + 314668555 * Real.sqrt 17) ≤ 0 by linarith) 1
  have h2 := hm (show 3 * (32440299472 - 7867928752 * Real.sqrt 17) ≤ 0 by linarith) 2
  have h3 := hm (show 64 * (-10605671261 + 2572253099 * Real.sqrt 17) ≤ 0 by linarith) 3
  have h4 := hm (show 5 * (85784031284 - 20805683692 * Real.sqrt 17) ≤ 0 by linarith) 4
  have h5 := hm (show 6 * (197798732932 - 47973239324 * Real.sqrt 17) ≤ 0 by linarith) 5
  have h6 := hm (show 7 * (-193832516055 + 47011290433 * Real.sqrt 17) ≤ 0 by linarith) 6
  have h7 := hm (show 8 * (-132672807253 + 32177882227 * Real.sqrt 17) ≤ 0 by linarith) 7
  have h8 := hm (show 9 * (75432873692 - 18295159172 * Real.sqrt 17) ≤ 0 by linarith) 8
  have h9 := hm (show 10 * (170513297282 - 41355549134 * Real.sqrt 17) ≤ 0 by linarith) 9
  have h10 := hm (show 11 * (-33414320906 + 8104163206 * Real.sqrt 17) ≤ 0 by linarith) 10
  have h11 := hm (show 24 * (-22164247583 + 5375619641 * Real.sqrt 17) ≤ 0 by linarith) 11
  rw [pow_one] at h1
  linarith

/-- `psiTwoStar` is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_psiTwoStar : StrictAntiOn psiTwoStar (Icc 0 1) :=
  strictAntiOn_Icc_of_hasDerivAt_neg hasDerivAt_psiTwoStar fun _ ht ↦ psiTwoStarDeriv_neg ht.1

private lemma psiTwoStar_root_tight_bracket :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ psiTwoStar t = 0) ∧
      ∀ t : ℝ, t ∈ Ioo 0 1 → psiTwoStar t = 0 →
        5656714 / 10000000 < t ∧ t < 5656715 / 10000000 := by
  obtain ⟨hlo, hhi⟩ := sqrt17_bounds
  exact existsUnique_and_bounds_of_strictAntiOn
    (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_psiTwoStar t).continuousAt).continuousOn
    strictAntiOn_psiTwoStar (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [psiTwoStar]; linarith) (by dsimp only [psiTwoStar]; linarith)

/-- Existence, uniqueness on `(0, 1)`, and enclosure `0.565671 < t < 0.565672` of the root of
`psiTwoStar`. -/
theorem existsUnique_root_psiTwoStar_Ioo :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ psiTwoStar t = 0) ∧
      ∀ t : ℝ, t ∈ Ioo 0 1 → psiTwoStar t = 0 → 0.565671 < t ∧ t < 0.565672 :=
  ⟨psiTwoStar_root_tight_bracket.1, fun t ht hr ↦
    let ⟨h1, h2⟩ := psiTwoStar_root_tight_bracket.2 t ht hr
    ⟨by linarith, by linarith⟩⟩

/-- The unique stationary root $a_{**} \in (0, 1)$ of $\Psi_2^*$ in Theorem 2.2. -/
noncomputable def bohrRogosinskiPseudoAreaRoot : ℝ :=
  Classical.choose existsUnique_root_psiTwoStar_Ioo.1

/-- `bohrRogosinskiPseudoAreaRoot` lies in `(0, 1)`. -/
theorem bohrRogosinskiPseudoAreaRoot_mem_Ioo : bohrRogosinskiPseudoAreaRoot ∈ Ioo 0 1 :=
  (Classical.choose_spec existsUnique_root_psiTwoStar_Ioo.1).1.1

/-- `bohrRogosinskiPseudoAreaRoot` solves `psiTwoStar t = 0`. -/
theorem psiTwoStar_bohrRogosinskiPseudoAreaRoot :
    psiTwoStar bohrRogosinskiPseudoAreaRoot = 0 :=
  (Classical.choose_spec existsUnique_root_psiTwoStar_Ioo.1).1.2

private lemma bohrRogosinskiPseudoAreaRoot_tight_bounds :
    5656714 / 10000000 < bohrRogosinskiPseudoAreaRoot ∧
      bohrRogosinskiPseudoAreaRoot < 5656715 / 10000000 :=
  psiTwoStar_root_tight_bracket.2 bohrRogosinskiPseudoAreaRoot
    bohrRogosinskiPseudoAreaRoot_mem_Ioo psiTwoStar_bohrRogosinskiPseudoAreaRoot

/-- Numerical enclosure `0.565671 < bohrRogosinskiPseudoAreaRoot < 0.565672`. -/
theorem bohrRogosinskiPseudoAreaRoot_bounds :
    0.565671 < bohrRogosinskiPseudoAreaRoot ∧ bohrRogosinskiPseudoAreaRoot < 0.565672 :=
  existsUnique_root_psiTwoStar_Ioo.2 bohrRogosinskiPseudoAreaRoot
    bohrRogosinskiPseudoAreaRoot_mem_Ioo psiTwoStar_bohrRogosinskiPseudoAreaRoot

/-- Optimal pseudo-area weight $\mu$ in Theorem 2.2. -/
noncomputable def bohrRogosinskiPseudoAreaMu : ℝ :=
  polyE1 bohrRogosinskiPseudoAreaRoot /
    (128 * (1 + bohrRogosinskiPseudoAreaRoot) ^ 3 * polyE2 bohrRogosinskiPseudoAreaRoot)

/-- Definitional formula for `bohrRogosinskiPseudoAreaMu`. -/
theorem bohrRogosinskiPseudoAreaMu_def :
    bohrRogosinskiPseudoAreaMu =
      polyE1 bohrRogosinskiPseudoAreaRoot /
        (128 * (1 + bohrRogosinskiPseudoAreaRoot) ^ 3 * polyE2 bohrRogosinskiPseudoAreaRoot) := by
  rfl

private lemma polyE1_tight_bounds {t : ℝ}
    (ht_lo : 5656714 / 10000000 < t) (ht_hi : t < 5656715 / 10000000) :
    6084.614 < polyE1 t ∧ polyE1 t < 6084.616 := by
  dsimp only [polyE1]
  obtain ⟨hlo, hhi⟩ := sqrt17_bounds
  have h0 : (0 : ℝ) ≤ 5656714 / 10000000 := by norm_num
  have nn {c : ℝ} (hc : 0 ≤ c) (k : ℕ) := term_bounds_nonneg hc h0 ht_lo.le ht_hi.le k
  have np {c : ℝ} (hc : c ≤ 0) (k : ℕ) := term_bounds_nonpos hc h0 ht_lo.le ht_hi.le k
  have b1 := nn (show 0 ≤ 8 * (-1166421 + 282995 * Real.sqrt 17) by linarith) 1
  have b2 := nn (show 0 ≤ 2287452 - 554244 * Real.sqrt 17 by linarith) 2
  have b3 := np (show 16 * (-974531 + 236341 * Real.sqrt 17) ≤ 0 by linarith) 3
  have b4 := np (show -40 * (-181177 + 43951 * Real.sqrt 17) ≤ 0 by linarith) 4
  have b5 := np (show 88788654 - 21534594 * Real.sqrt 17 ≤ 0 by linarith) 5
  have b6 := np (show 7 * (-2416805 + 586147 * Real.sqrt 17) ≤ 0 by linarith) 6
  have b7 := np (show 32 * (-3664887 + 888865 * Real.sqrt 17) ≤ 0 by linarith) 7
  have b8 := np (show 36 * (-1952633 + 473583 * Real.sqrt 17) ≤ 0 by linarith) 8
  rw [pow_one, pow_one] at b1
  exact ⟨by linarith only [hlo, hhi, b1.1, b2.1, b3.1, b4.1, b5.1, b6.1, b7.1, b8.1],
    by linarith only [hlo, hhi, b1.2, b2.2, b3.2, b4.2, b5.2, b6.2, b7.2, b8.2]⟩

private lemma polyE2_tight_bounds {t : ℝ}
    (ht_lo : 5656714 / 10000000 < t) (ht_hi : t < 5656715 / 10000000) :
    0.770137 < polyE2 t ∧ polyE2 t < 0.770139 := by
  dsimp only [polyE2]
  obtain ⟨hlo, hhi⟩ := sqrt17_bounds
  have h0 : (0 : ℝ) ≤ 5656714 / 10000000 := by norm_num
  have np {c : ℝ} (hc : c ≤ 0) (k : ℕ) := term_bounds_nonpos hc h0 ht_lo.le ht_hi.le k
  have b1 := np (show -33442 + 8110 * Real.sqrt 17 ≤ 0 by linarith) 1
  have b2 := np (show -3 * (-36847 + 8937 * Real.sqrt 17) ≤ 0 by linarith) 2
  have b3 := np (show 7 * (-11351 + 2753 * Real.sqrt 17) ≤ 0 by linarith) 3
  rw [pow_one, pow_one] at b1
  exact ⟨by linarith only [hlo, hhi, b1.1, b2.1, b3.1],
    by linarith only [hlo, hhi, b1.2, b2.2, b3.2]⟩

/-- Numerical enclosure `16.0824 < bohrRogosinskiPseudoAreaMu < 16.0825`. -/
theorem bohrRogosinskiPseudoAreaMu_bounds :
    16.0824 < bohrRogosinskiPseudoAreaMu ∧ bohrRogosinskiPseudoAreaMu < 16.0825 := by
  rw [bohrRogosinskiPseudoAreaMu_def]
  obtain ⟨hlo, hhi⟩ := bohrRogosinskiPseudoAreaRoot_tight_bounds
  obtain ⟨hE1_lo, hE1_hi⟩ := polyE1_tight_bounds hlo hhi
  obtain ⟨hE2_lo, hE2_hi⟩ := polyE2_tight_bounds hlo hhi
  have hpow_lo : (1 + (5656714 / 10000000 : ℝ)) ^ 3 < (1 + bohrRogosinskiPseudoAreaRoot) ^ 3 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num : 3 ≠ 0)
  have hpow_hi : (1 + bohrRogosinskiPseudoAreaRoot) ^ 3 < (1 + (5656715 / 10000000 : ℝ)) ^ 3 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num : 3 ≠ 0)
  have hden_lo : 128 * (1 + (5656714 / 10000000 : ℝ)) ^ 3 * 0.770137 <
      128 * (1 + bohrRogosinskiPseudoAreaRoot) ^ 3 * polyE2 bohrRogosinskiPseudoAreaRoot := by
    nlinarith
  have hden_hi : 128 * (1 + bohrRogosinskiPseudoAreaRoot) ^ 3 *
      polyE2 bohrRogosinskiPseudoAreaRoot <
      128 * (1 + (5656715 / 10000000 : ℝ)) ^ 3 * 0.770139 := by nlinarith
  have hpos_den : 0 < 128 * (1 + bohrRogosinskiPseudoAreaRoot) ^ 3 *
      polyE2 bohrRogosinskiPseudoAreaRoot := by nlinarith
  exact ⟨(lt_div_iff₀ hpos_den).mpr (by linarith), (div_lt_iff₀ hpos_den).mpr (by linarith)⟩

/-- Positivity of `bohrRogosinskiPseudoAreaMu`. -/
theorem bohrRogosinskiPseudoAreaMu_pos : 0 < bohrRogosinskiPseudoAreaMu :=
  lt_trans (by norm_num) bohrRogosinskiPseudoAreaMu_bounds.1

/-! ### Theorem 2.2 Radial Majorant, Identity at $r_0$, and Sharpness -/

/-- Radial majorant $\mathcal{J}_f^*(r)$ in Theorem 2.2. -/
noncomputable def pseudoAreaMajorant (mu a r : ℝ) : ℝ :=
  (r + a) / (1 + r * a) + r * (1 - a ^ 2) / (1 + a * r) ^ 2 + (1 - a ^ 2) * r ^ 2 / (1 - r) +
    ((221 - 43 * Real.sqrt 17) / 64) *
      (r ^ 2 * (1 - a ^ 2) ^ 2 / ((1 - r ^ 2) * (1 - r ^ 2 * a ^ 4))) +
    mu * (r ^ 2 * (1 - a ^ 2) ^ 2 / ((1 - r ^ 2) * (1 - r ^ 2 * a ^ 4))) ^ 2

/-- Definitional formula for `pseudoAreaMajorant`. -/
theorem pseudoAreaMajorant_def (mu a r : ℝ) :
    pseudoAreaMajorant mu a r =
      (r + a) / (1 + r * a) + r * (1 - a ^ 2) / (1 + a * r) ^ 2 +
        (1 - a ^ 2) * r ^ 2 / (1 - r) +
        ((221 - 43 * Real.sqrt 17) / 64) *
          (r ^ 2 * (1 - a ^ 2) ^ 2 / ((1 - r ^ 2) * (1 - r ^ 2 * a ^ 4))) +
        mu * (r ^ 2 * (1 - a ^ 2) ^ 2 / ((1 - r ^ 2) * (1 - r ^ 2 * a ^ 4))) ^ 2 := by
  rfl

/-- Radial monotonicity of `pseudoAreaMajorant` for `0 ≤ mu`, `a ∈ [0, 1]`, and
`0 ≤ r₁ ≤ r₂ < 1`. -/
theorem pseudoAreaMajorant_mono_radius {mu a r₁ r₂ : ℝ} (hmu : 0 ≤ mu) (ha : a ∈ Icc 0 1)
    (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    pseudoAreaMajorant mu a r₁ ≤ pseudoAreaMajorant mu a r₂ := by
  rw [pseudoAreaMajorant_def, pseudoAreaMajorant_def]
  have hderiv : (r₁ + a) / (1 + r₁ * a) + r₁ * (1 - a ^ 2) / (1 + a * r₁) ^ 2 +
      (1 - a ^ 2) * r₁ ^ 2 / (1 - r₁) ≤
      (r₂ + a) / (1 + r₂ * a) + r₂ * (1 - a ^ 2) / (1 + a * r₂) ^ 2 +
        (1 - a ^ 2) * r₂ ^ 2 / (1 - r₂) := by
    simpa only [bohrRogosinskiDerivMajorant_def] using
      bohrRogosinskiDerivMajorant_mono_radius ha hr₁ h12 hr₂
  have hr₂_nn : 0 ≤ r₂ := hr₁.trans h12
  have ha4_le : a ^ 4 ≤ 1 := by
    have : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
    nlinarith [sq_nonneg a]
  have hr12_sq : r₁ ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ hr₁ h12 2
  have h1r1_pos : 0 < 1 - r₁ ^ 2 := by nlinarith
  have h1r2_pos : 0 < 1 - r₂ ^ 2 := by nlinarith
  have h1r2a4_pos : 0 < 1 - r₂ ^ 2 * a ^ 4 := by
    have : r₂ ^ 2 < 1 := by nlinarith
    nlinarith [show (0 : ℝ) ≤ a ^ 4 by positivity]
  have hd_pos : 0 < (1 - r₂ ^ 2) * (1 - r₂ ^ 2 * a ^ 4) := mul_pos h1r2_pos h1r2a4_pos
  have hd_le : (1 - r₂ ^ 2) * (1 - r₂ ^ 2 * a ^ 4) ≤ (1 - r₁ ^ 2) * (1 - r₁ ^ 2 * a ^ 4) :=
    mul_le_mul (by linarith)
      (by have : r₁ ^ 2 * a ^ 4 ≤ r₂ ^ 2 * a ^ 4 :=
            mul_le_mul_of_nonneg_right hr12_sq (by positivity); linarith)
      h1r2a4_pos.le h1r1_pos.le
  have hy_nn : 0 ≤ r₁ ^ 2 * (1 - a ^ 2) ^ 2 / ((1 - r₁ ^ 2) * (1 - r₁ ^ 2 * a ^ 4)) := by
    have : 0 < (1 - r₁ ^ 2) * (1 - r₁ ^ 2 * a ^ 4) := hd_pos.trans_le hd_le
    positivity
  have hy_le : r₁ ^ 2 * (1 - a ^ 2) ^ 2 / ((1 - r₁ ^ 2) * (1 - r₁ ^ 2 * a ^ 4)) ≤
      r₂ ^ 2 * (1 - a ^ 2) ^ 2 / ((1 - r₂ ^ 2) * (1 - r₂ ^ 2 * a ^ 4)) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hr12_sq (sq_nonneg _)) hd_pos hd_le
  have hy2_le := pow_le_pow_left₀ hy_nn hy_le 2
  have hc221 : 0 ≤ (221 - 43 * Real.sqrt 17) / 64 := by
    have : Real.sqrt 17 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  nlinarith

/-- Exact algebraic identity for `pseudoAreaMajorant mu a bohrRogosinskiSharpRadius` in terms of
`polyE3`. -/
theorem pseudoAreaMajorant_at_sharpRadius (mu a : ℝ) (ha_den : 4 + (Real.sqrt 17 - 3) * a ≠ 0)
    (ha_den4 : 8 + (3 * Real.sqrt 17 - 13) * a ^ 4 ≠ 0) :
    pseudoAreaMajorant mu a bohrRogosinskiSharpRadius =
      1 - 8 * (1 - a) ^ 3 * polyE3 mu a /
        ((5 - 3 * Real.sqrt 17) ^ 2 * (7 - Real.sqrt 17) *
          (4 + (Real.sqrt 17 - 3) * a) ^ 2 * (8 + (3 * Real.sqrt 17 - 13) * a ^ 4) ^ 2) := by
  rw [pseudoAreaMajorant_def, bohrRogosinskiSharpRadius_def]
  dsimp only [polyE3]; rw [polyL_apply]
  obtain ⟨hs2, hs3, hs4, hs5, hs6, _, _⟩ := sqrt17_pows
  obtain ⟨hslo, hshi⟩ := sqrt17_bounds
  have hd0 : 5 - 3 * Real.sqrt 17 ≠ 0 := by linarith
  have h7s : 7 - Real.sqrt 17 ≠ 0 := by linarith
  let r0 : ℝ := (Real.sqrt 17 - 3) / 4
  let d0 : ℝ := 5 - 3 * Real.sqrt 17
  let d1 : ℝ := 7 - Real.sqrt 17
  let d2 : ℝ := 4 + (Real.sqrt 17 - 3) * a
  let d3 : ℝ := 8 + (3 * Real.sqrt 17 - 13) * a ^ 4
  let D : ℝ := d0 ^ 2 * d1 * d2 ^ 2 * d3 ^ 2
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd0) h7s)
    (pow_ne_zero 2 ha_den)) (pow_ne_zero 2 ha_den4)
  have hd1_4 : d1 / 4 ≠ 0 := div_ne_zero h7s (by norm_num)
  have hd2_4 : d2 / 4 ≠ 0 := div_ne_zero ha_den (by norm_num)
  have hd03_64 : (-d0 / 8) * (d3 / 8) ≠ 0 :=
    mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hd0) (by norm_num))
      (div_ne_zero ha_den4 (by norm_num))
  have h1r : 1 - r0 = d1 / 4 := by dsimp only [r0, d1]; ring
  have h1ra : 1 + r0 * a = d2 / 4 := by dsimp only [r0, d2]; ring
  have h1ar : 1 + a * r0 = d2 / 4 := by dsimp only [r0, d2]; ring
  have h1r2 : 1 - r0 ^ 2 = -d0 / 8 := by
    dsimp only [r0, d0]; linear_combination -(1 / 16 : ℝ) * hs2
  have h1r2a4 : 1 - r0 ^ 2 * a ^ 4 = d3 / 8 := by
    dsimp only [r0, d3]; linear_combination -(1 / 16 : ℝ) * a ^ 4 * hs2
  change (r0 + a) / (1 + r0 * a) + r0 * (1 - a ^ 2) / (1 + a * r0) ^ 2 +
      (1 - a ^ 2) * r0 ^ 2 / (1 - r0) + ((221 - 43 * Real.sqrt 17) / 64) *
        (r0 ^ 2 * (1 - a ^ 2) ^ 2 / ((1 - r0 ^ 2) * (1 - r0 ^ 2 * a ^ 4))) +
      mu * (r0 ^ 2 * (1 - a ^ 2) ^ 2 / ((1 - r0 ^ 2) * (1 - r0 ^ 2 * a ^ 4))) ^ 2 =
    1 - 8 * (1 - a) ^ 3 * _ / D
  have hsub (x : ℝ) : (1 : ℝ) - x / D = (D - x) / D := by rw [sub_div, div_self hD]
  rw [h1r, h1ra, h1ar, h1r2, h1r2a4, hsub, eq_div_iff hD]
  have hm1 : (r0 + a) / (d2 / 4) * D = 4 * (r0 + a) * d0 ^ 2 * d1 * d2 * d3 ^ 2 := by
    rw [div_mul_eq_mul_div, div_eq_iff hd2_4]; dsimp only [D]; ring
  have hm2 : r0 * (1 - a ^ 2) / (d2 / 4) ^ 2 * D =
      16 * r0 * (1 - a ^ 2) * d0 ^ 2 * d1 * d3 ^ 2 := by
    rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hd2_4)]; dsimp only [D]; ring
  have hm3 : (1 - a ^ 2) * r0 ^ 2 / (d1 / 4) * D =
      4 * (1 - a ^ 2) * r0 ^ 2 * d0 ^ 2 * d2 ^ 2 * d3 ^ 2 := by
    rw [div_mul_eq_mul_div, div_eq_iff hd1_4]; dsimp only [D]; ring
  have hm4 : (221 - 43 * Real.sqrt 17) / 64 *
      (r0 ^ 2 * (1 - a ^ 2) ^ 2 / ((-d0 / 8) * (d3 / 8))) * D =
      -(221 - 43 * Real.sqrt 17) * r0 ^ 2 * (1 - a ^ 2) ^ 2 * d0 * d1 * d2 ^ 2 * d3 := by
    rw [div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (by norm_num) hd03_64)]
    dsimp only [D]; ring
  have hm5 : mu * (r0 ^ 2 * (1 - a ^ 2) ^ 2 / ((-d0 / 8) * (d3 / 8))) ^ 2 * D =
      mu * 4096 * (r0 ^ 2 * (1 - a ^ 2) ^ 2) ^ 2 * d1 * d2 ^ 2 := by
    rw [div_pow, mul_div_assoc', div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hd03_64)]
    dsimp only [D]; ring
  have hr0_2 : r0 ^ 2 = (13 - 3 * Real.sqrt 17) / 8 := by
    dsimp only [r0]; linear_combination (1 / 16 : ℝ) * hs2
  have hr0_4 : r0 ^ 4 = (161 - 39 * Real.sqrt 17) / 32 := by
    rw [show r0 ^ 4 = (r0 ^ 2) ^ 2 by ring, hr0_2]; ring_nf; simp only [hs2]; ring
  have hd0_2 : d0 ^ 2 = 178 - 30 * Real.sqrt 17 := by
    dsimp only [d0]; ring_nf; simp only [hs2]; ring
  have hd2_2 : d2 ^ 2 = 16 + 8 * (Real.sqrt 17 - 3) * a + (26 - 6 * Real.sqrt 17) * a ^ 2 := by
    dsimp only [d2]; ring_nf; simp only [hs2]; ring
  have hd3_2 : d3 ^ 2 = 64 + 16 * (3 * Real.sqrt 17 - 13) * a ^ 4 +
      (322 - 78 * Real.sqrt 17) * a ^ 8 := by dsimp only [d3]; ring_nf; simp only [hs2]; ring
  have h_mu_core : 4096 * r0 ^ 4 * d1 * d2 ^ 2 =
      1024 * ((3580 - 868 * Real.sqrt 17) + 4 * (-3187 + 773 * Real.sqrt 17) * a +
        (11351 - 2753 * Real.sqrt 17) * a ^ 2) := by
    rw [hr0_4, hd2_2]; dsimp only [d1]; ring_nf; simp only [hs2, hs3]; ring
  have h_mu : mu * 4096 * (r0 ^ 2 * (1 - a ^ 2) ^ 2) ^ 2 * d1 * d2 ^ 2 =
      8 * (1 - a) ^ 3 * (128 * mu * (1 - a) * (1 + a) ^ 4 *
        (3580 - 868 * Real.sqrt 17 + 4 * (-3187 + 773 * Real.sqrt 17) * a +
          (11351 - 2753 * Real.sqrt 17) * a ^ 2)) := by
    rw [show mu * 4096 * (r0 ^ 2 * (1 - a ^ 2) ^ 2) ^ 2 * d1 * d2 ^ 2 =
      mu * (1 - a ^ 2) ^ 4 * (4096 * r0 ^ 4 * d1 * d2 ^ 2) by ring, h_mu_core]; ring
  have h_const : 4 * (r0 + a) * d0 ^ 2 * d1 * d2 * d3 ^ 2 +
      16 * r0 * (1 - a ^ 2) * d0 ^ 2 * d1 * d3 ^ 2 +
      4 * (1 - a ^ 2) * r0 ^ 2 * d0 ^ 2 * d2 ^ 2 * d3 ^ 2 +
      -(221 - 43 * Real.sqrt 17) * r0 ^ 2 * (1 - a ^ 2) ^ 2 * d0 * d1 * d2 ^ 2 * d3 =
      D - 8 * (1 - a) ^ 3 * ((2689648 - 651024 * Real.sqrt 17) +
        (321568 - 77024 * Real.sqrt 17) * a + 4 * (-1166421 + 282995 * Real.sqrt 17) * a ^ 2 +
        (762484 - 184748 * Real.sqrt 17) * a ^ 3 +
        4 * (-974531 + 236341 * Real.sqrt 17) * a ^ 4 -
        8 * (-181177 + 43951 * Real.sqrt 17) * a ^ 5 +
        (14798109 - 3589099 * Real.sqrt 17) * a ^ 6 +
        (-2416805 + 586147 * Real.sqrt 17) * a ^ 7 +
        4 * (-3664887 + 888865 * Real.sqrt 17) * a ^ 8 +
        4 * (-1952633 + 473583 * Real.sqrt 17) * a ^ 9) := by
    rw [← sub_eq_zero]; dsimp only [D]; rw [hr0_2, hd0_2, hd2_2, hd3_2]
    dsimp only [r0, d0, d1, d2, d3]; ring_nf; simp only [hs2, hs3, hs4, hs5, hs6]; ring
  rw [add_mul, add_mul, add_mul, add_mul, hm1, hm2, hm3, hm4, hm5, h_mu]
  linear_combination h_const

private noncomputable def polyP22 (a : ℝ) : ℝ :=
  polyE3 0 a

private noncomputable def polyR22 (a : ℝ) : ℝ :=
  128 * (1 - a) * (1 + a) ^ 4 * polyL a

private lemma polyE3_eq_sub (mu a : ℝ) :
    polyE3 mu a = polyP22 a - mu * polyR22 a := by
  dsimp only [polyP22, polyR22, polyE3]; ring

private lemma hasDerivAt_polyP22 (a : ℝ) : HasDerivAt polyP22 (polyE1 a) a := by
  let s := Real.sqrt 17
  convert hasDerivAt_poly12
    (2689648 - 651024 * s) (321568 - 77024 * s) (4 * (-1166421 + 282995 * s))
    (762484 - 184748 * s) (4 * (-974531 + 236341 * s)) (-8 * (-181177 + 43951 * s))
    (14798109 - 3589099 * s) (-2416805 + 586147 * s) (4 * (-3664887 + 888865 * s))
    (4 * (-1952633 + 473583 * s)) 0 0 0 a using 1
  · ext u; dsimp only [polyP22, polyE3]; ring
  · dsimp only [polyE1]; ring

private lemma hasDerivAt_polyR22 (a : ℝ) :
    HasDerivAt polyR22 (128 * (1 + a) ^ 3 * polyE2 a) a := by
  let l0 : ℝ := 3580 - 868 * Real.sqrt 17
  let l1 : ℝ := 4 * (-3187 + 773 * Real.sqrt 17)
  let l2 : ℝ := 11351 - 2753 * Real.sqrt 17
  convert hasDerivAt_poly12
    (128 * l0) (128 * (l1 + 3 * l0)) (128 * (l2 + 3 * l1 + 2 * l0))
    (128 * (3 * l2 + 2 * l1 - 2 * l0)) (128 * (2 * l2 - 2 * l1 - 3 * l0))
    (128 * (-2 * l2 - 3 * l1 - l0)) (128 * (-3 * l2 - l1)) (128 * (-l2)) 0 0 0 0 0 a using 1
  · ext u; dsimp only [polyR22, l0, l1, l2]; rw [polyL_apply]; ring
  · dsimp only [polyE2, l0, l1, l2]; ring

private lemma wronskian_poly22 (a : ℝ) :
    polyE1 a * polyR22 a - polyP22 a * (128 * (1 + a) ^ 3 * polyE2 a) =
      -1024 * (1 + a) ^ 3 * psiTwoStar a := by
  dsimp only [polyE1, polyR22, polyP22, polyE3, polyE2, psiTwoStar]
  rw [polyL_apply]
  have hs2 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  ring_nf; simp only [hs2]; ring

/-- Nonnegativity of `polyE3 bohrRogosinskiPseudoAreaMu a` on `[0, 1]`. -/
theorem polyE3_nonneg_of_mem_Icc {a : ℝ} (ha : a ∈ Icc 0 1) :
    0 ≤ polyE3 bohrRogosinskiPseudoAreaMu a := by
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · rw [polyE3_eq_sub, show polyR22 1 = 0 by dsimp only [polyR22]; ring, mul_zero, sub_zero]
    dsimp only [polyP22, polyE3]; obtain ⟨hlo, hhi⟩ := sqrt17_bounds; linarith
  · rw [polyE3_eq_sub, bohrRogosinskiPseudoAreaMu_def]
    refine sub_mul_nonneg_of_quot_stationary bohrRogosinskiPseudoAreaRoot_mem_Ioo
      hasDerivAt_polyP22 hasDerivAt_polyR22 ?_ ?_ ?_ ?_ ?_ a ⟨ha.1, ha1⟩
    · intro x hx; dsimp only [polyR22]
      have hL := polyL_pos hx.1; have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      have h1px : 0 < 1 + x := by linarith [hx.1]
      positivity
    · obtain ⟨hlo, hhi⟩ := bohrRogosinskiPseudoAreaRoot_tight_bounds
      obtain ⟨hE2_lo, _⟩ := polyE2_tight_bounds hlo hhi
      have h1r : 0 < 1 + bohrRogosinskiPseudoAreaRoot := by
        linarith [bohrRogosinskiPseudoAreaRoot_mem_Ioo.1]
      nlinarith [pow_pos h1r 3]
    · rw [wronskian_poly22, psiTwoStar_bohrRogosinskiPseudoAreaRoot]; ring
    · intro x hx; rw [wronskian_poly22]
      have hpsi : 0 ≤ psiTwoStar x := by
        rcases eq_or_lt_of_le hx.2 with rfl | hlt
        · rw [psiTwoStar_bohrRogosinskiPseudoAreaRoot]
        · rw [← psiTwoStar_bohrRogosinskiPseudoAreaRoot]
          exact (strictAntiOn_psiTwoStar
            ⟨hx.1, hx.2.trans bohrRogosinskiPseudoAreaRoot_mem_Ioo.2.le⟩
            (Ioo_subset_Icc_self bohrRogosinskiPseudoAreaRoot_mem_Ioo) hlt).le
      nlinarith [pow_nonneg (by linarith [hx.1] : 0 ≤ 1 + x) 3]
    · intro x hx; rw [wronskian_poly22]
      have hpsi : psiTwoStar x ≤ 0 := by
        rcases eq_or_lt_of_le hx.1 with rfl | hlt
        · rw [psiTwoStar_bohrRogosinskiPseudoAreaRoot]
        · rw [← psiTwoStar_bohrRogosinskiPseudoAreaRoot]
          exact (strictAntiOn_psiTwoStar
            (Ioo_subset_Icc_self bohrRogosinskiPseudoAreaRoot_mem_Ioo)
            ⟨bohrRogosinskiPseudoAreaRoot_mem_Ioo.1.le.trans hx.1, hx.2.le⟩ hlt).le
      nlinarith [pow_nonneg (by linarith [bohrRogosinskiPseudoAreaRoot_mem_Ioo.1, hx.1] :
        0 ≤ 1 + x) 3]

private lemma pseudoAreaMajorant_den_factors_pos {a : ℝ} (ha : a ∈ Icc 0 1) :
    0 < 4 + (Real.sqrt 17 - 3) * a ∧ 0 < 8 + (3 * Real.sqrt 17 - 13) * a ^ 4 := by
  obtain ⟨hlo, hhi⟩ := sqrt17_bounds
  have : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
  have : a ^ 4 ≤ 1 := by nlinarith [sq_nonneg a]
  exact ⟨by nlinarith [ha.1], by nlinarith⟩

private lemma pseudoAreaMajorant_sharpRadius_den_pos {a : ℝ} (ha : a ∈ Icc 0 1) :
    0 < (5 - 3 * Real.sqrt 17) ^ 2 * (7 - Real.sqrt 17) *
      (4 + (Real.sqrt 17 - 3) * a) ^ 2 * (8 + (3 * Real.sqrt 17 - 13) * a ^ 4) ^ 2 := by
  obtain ⟨hlo, hhi⟩ := sqrt17_bounds
  obtain ⟨h4a, h8a4⟩ := pseudoAreaMajorant_den_factors_pos ha
  have hd0 : 5 - 3 * Real.sqrt 17 ≠ 0 := by linarith
  have h7s : 0 < 7 - Real.sqrt 17 := by linarith
  positivity

private lemma one_sub_sq_mul_pos {a r : ℝ} (ha : a ∈ Ico 0 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < (1 - r ^ 2) * (1 - r ^ 2 * a ^ 4) := by
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have ha2 : a ^ 2 < 1 := by nlinarith [ha.1, ha.2]
  have ha4 : a ^ 4 < 1 := by nlinarith [sq_nonneg a]
  have h1r2a4 : 0 < 1 - r ^ 2 * a ^ 4 := by nlinarith [sq_nonneg r, sq_nonneg (a ^ 2)]
  exact mul_pos h1r2 h1r2a4

/-- Sharp upper bound `pseudoAreaMajorant bohrRogosinskiPseudoAreaMu a r ≤ 1` for
`a ∈ [0, 1]` and `r ∈ [0, r₀]`. -/
theorem pseudoAreaMajorant_le_one {a r : ℝ} (ha : a ∈ Icc 0 1)
    (hr : r ∈ Icc 0 bohrRogosinskiSharpRadius) :
    pseudoAreaMajorant bohrRogosinskiPseudoAreaMu a r ≤ 1 := by
  refine (pseudoAreaMajorant_mono_radius bohrRogosinskiPseudoAreaMu_pos.le ha hr.1 hr.2
    bohrRogosinskiSharpRadius_lt_one).trans ?_
  obtain ⟨h4a, h8a4⟩ := pseudoAreaMajorant_den_factors_pos ha
  rw [pseudoAreaMajorant_at_sharpRadius bohrRogosinskiPseudoAreaMu a h4a.ne' h8a4.ne']
  have hnum : 0 ≤ 8 * (1 - a) ^ 3 * polyE3 bohrRogosinskiPseudoAreaMu a :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (sub_nonneg.mpr ha.2) 3))
      (polyE3_nonneg_of_mem_Icc ha)
  have hdiv : 0 ≤ 8 * (1 - a) ^ 3 * polyE3 bohrRogosinskiPseudoAreaMu a /
      ((5 - 3 * Real.sqrt 17) ^ 2 * (7 - Real.sqrt 17) *
        (4 + (Real.sqrt 17 - 3) * a) ^ 2 * (8 + (3 * Real.sqrt 17 - 13) * a ^ 4) ^ 2) :=
    div_nonneg hnum (pseudoAreaMajorant_sharpRadius_den_pos ha).le
  linarith

/-- Equality `pseudoAreaMajorant bohrRogosinskiPseudoAreaMu a_{**} r₀ = 1` at the stationary
point. -/
theorem pseudoAreaMajorant_bohrRogosinskiPseudoAreaRoot_eq_one :
    pseudoAreaMajorant bohrRogosinskiPseudoAreaMu bohrRogosinskiPseudoAreaRoot
      bohrRogosinskiSharpRadius = 1 := by
  have ha_mem := bohrRogosinskiPseudoAreaRoot_mem_Ioo
  obtain ⟨h4a, h8a4⟩ := pseudoAreaMajorant_den_factors_pos (Ioo_subset_Icc_self ha_mem)
  rw [pseudoAreaMajorant_at_sharpRadius bohrRogosinskiPseudoAreaMu
    bohrRogosinskiPseudoAreaRoot h4a.ne' h8a4.ne']
  have hE3_zero : polyE3 bohrRogosinskiPseudoAreaMu bohrRogosinskiPseudoAreaRoot = 0 := by
    rw [polyE3_eq_sub, bohrRogosinskiPseudoAreaMu_def]
    obtain ⟨hcf_lo, hcf_hi⟩ := bohrRogosinskiPseudoAreaRoot_tight_bounds
    obtain ⟨hE2_lo, _⟩ := polyE2_tight_bounds hcf_lo hcf_hi
    have h1r : 0 < 1 + bohrRogosinskiPseudoAreaRoot := by linarith [ha_mem.1]
    have hR'ne : 128 * (1 + bohrRogosinskiPseudoAreaRoot) ^ 3 *
        polyE2 bohrRogosinskiPseudoAreaRoot ≠ 0 := by nlinarith [pow_pos h1r 3]
    have hw := wronskian_poly22 bohrRogosinskiPseudoAreaRoot
    rw [psiTwoStar_bohrRogosinskiPseudoAreaRoot] at hw
    rw [sub_eq_zero, div_mul_eq_mul_div, eq_div_iff hR'ne]
    linear_combination -hw
  rw [hE3_zero, mul_zero, zero_div, sub_zero]

/-- Strict excess `1 < pseudoAreaMajorant mu' a_{**} r₀` for any
`mu' > bohrRogosinskiPseudoAreaMu`. -/
theorem one_lt_pseudoAreaMajorant_bohrRogosinskiPseudoAreaRoot_of_gt {mu' : ℝ}
    (hmu : bohrRogosinskiPseudoAreaMu < mu') :
    1 < pseudoAreaMajorant mu' bohrRogosinskiPseudoAreaRoot bohrRogosinskiSharpRadius := by
  have h1 := pseudoAreaMajorant_bohrRogosinskiPseudoAreaRoot_eq_one
  have ha_mem := bohrRogosinskiPseudoAreaRoot_mem_Ioo
  have hden := one_sub_sq_mul_pos ⟨ha_mem.1.le, ha_mem.2⟩ bohrRogosinskiSharpRadius_pos.le
    bohrRogosinskiSharpRadius_lt_one
  have hy_pos : 0 < (bohrRogosinskiSharpRadius ^ 2 * (1 - bohrRogosinskiPseudoAreaRoot ^ 2) ^ 2 /
      ((1 - bohrRogosinskiSharpRadius ^ 2) *
        (1 - bohrRogosinskiSharpRadius ^ 2 * bohrRogosinskiPseudoAreaRoot ^ 4))) ^ 2 := by
    have hr0 := bohrRogosinskiSharpRadius_pos
    have h1a2 : 0 < 1 - bohrRogosinskiPseudoAreaRoot ^ 2 := by nlinarith [ha_mem.1, ha_mem.2]
    positivity
  have hdiff : pseudoAreaMajorant mu' bohrRogosinskiPseudoAreaRoot bohrRogosinskiSharpRadius -
      pseudoAreaMajorant bohrRogosinskiPseudoAreaMu bohrRogosinskiPseudoAreaRoot
        bohrRogosinskiSharpRadius =
      (mu' - bohrRogosinskiPseudoAreaMu) *
        (bohrRogosinskiSharpRadius ^ 2 * (1 - bohrRogosinskiPseudoAreaRoot ^ 2) ^ 2 /
          ((1 - bohrRogosinskiSharpRadius ^ 2) *
            (1 - bohrRogosinskiSharpRadius ^ 2 * bohrRogosinskiPseudoAreaRoot ^ 4))) ^ 2 := by
    rw [pseudoAreaMajorant_def, pseudoAreaMajorant_def]; ring
  nlinarith

/-! ### Theorem 2.2 Errata Witnesses -/

/-- Printed polynomial $\Psi_2^*(t)$ in Theorem 2.2 with the typographical quadratic coefficient
$-32(-129741581 + 314668555\sqrt{17}) t^2$ (missing one `1` digit in `1297411581`). -/
noncomputable def psiTwoStarPrinted (t : ℝ) : ℝ :=
  let s := Real.sqrt 17
  128 * (-12782703 + 3100265 * s) + 64 * (-207084487 + 50225361 * s) * t -
    32 * (-129741581 + 314668555 * s) * t ^ 2 + (32440299472 - 7867928752 * s) * t ^ 3 +
    16 * (-10605671261 + 2572253099 * s) * t ^ 4 + (85784031284 - 20805683692 * s) * t ^ 5 +
    (197798732932 - 47973239324 * s) * t ^ 6 + (-193832516055 + 47011290433 * s) * t ^ 7 +
    (-132672807253 + 32177882227 * s) * t ^ 8 + (75432873692 - 18295159172 * s) * t ^ 9 +
    (170513297282 - 41355549134 * s) * t ^ 10 + (-33414320906 + 8104163206 * s) * t ^ 11 +
    2 * (-22164247583 + 5375619641 * s) * t ^ 12

/-- Definitional formula for `psiTwoStarPrinted`. -/
theorem psiTwoStarPrinted_def (t : ℝ) :
    psiTwoStarPrinted t =
      let s := Real.sqrt 17
      128 * (-12782703 + 3100265 * s) + 64 * (-207084487 + 50225361 * s) * t -
        32 * (-129741581 + 314668555 * s) * t ^ 2 + (32440299472 - 7867928752 * s) * t ^ 3 +
        16 * (-10605671261 + 2572253099 * s) * t ^ 4 + (85784031284 - 20805683692 * s) * t ^ 5 +
        (197798732932 - 47973239324 * s) * t ^ 6 + (-193832516055 + 47011290433 * s) * t ^ 7 +
        (-132672807253 + 32177882227 * s) * t ^ 8 + (75432873692 - 18295159172 * s) * t ^ 9 +
        (170513297282 - 41355549134 * s) * t ^ 10 + (-33414320906 + 8104163206 * s) * t ^ 11 +
        2 * (-22164247583 + 5375619641 * s) * t ^ 12 := by
  rfl

private lemma hasDerivAt_psiTwoStarPrinted (t : ℝ) :
    HasDerivAt psiTwoStarPrinted (psiTwoStarDeriv t - 74730880000 * t) t := by
  convert (hasDerivAt_psiTwoStar t).fun_add ((hasDerivAt_pow 2 t).const_mul (-37365440000 : ℝ))
    using 1
  · ext u; dsimp only [psiTwoStarPrinted, psiTwoStar]; ring
  · ring

/-- `psiTwoStarPrinted` is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_psiTwoStarPrinted : StrictAntiOn psiTwoStarPrinted (Icc 0 1) := by
  refine strictAntiOn_Icc_of_hasDerivAt_neg hasDerivAt_psiTwoStarPrinted fun t ht ↦ ?_
  have h1 := psiTwoStarDeriv_neg ht.1
  linarith [ht.1]

/-- Existence, uniqueness on `(0, 1)`, and enclosure `0 < t < 1 / 2000` of the root of the
printed polynomial `psiTwoStarPrinted`. -/
theorem existsUnique_root_psiTwoStarPrinted_Ioo :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ psiTwoStarPrinted t = 0) ∧
      ∀ t : ℝ, t ∈ Ioo 0 1 → psiTwoStarPrinted t = 0 → 0 < t ∧ t < 1 / 2000 := by
  obtain ⟨hlo, hhi⟩ := sqrt17_bounds
  exact existsUnique_and_bounds_of_strictAntiOn
    (continuous_iff_continuousAt.mpr
      fun t ↦ (hasDerivAt_psiTwoStarPrinted t).continuousAt).continuousOn
    strictAntiOn_psiTwoStarPrinted (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [psiTwoStarPrinted]; linarith) (by dsimp only [psiTwoStarPrinted]; linarith)

/-- The unique root in `(0, 1)` of the printed polynomial `psiTwoStarPrinted`. -/
noncomputable def bohrRogosinskiPseudoAreaRootPrinted : ℝ :=
  Classical.choose existsUnique_root_psiTwoStarPrinted_Ioo.1

/-- `bohrRogosinskiPseudoAreaRootPrinted` lies in `(0, 1)`. -/
theorem bohrRogosinskiPseudoAreaRootPrinted_mem_Ioo :
    bohrRogosinskiPseudoAreaRootPrinted ∈ Ioo 0 1 :=
  (Classical.choose_spec existsUnique_root_psiTwoStarPrinted_Ioo.1).1.1

/-- `bohrRogosinskiPseudoAreaRootPrinted` solves `psiTwoStarPrinted t = 0`. -/
theorem psiTwoStarPrinted_bohrRogosinskiPseudoAreaRootPrinted :
    psiTwoStarPrinted bohrRogosinskiPseudoAreaRootPrinted = 0 :=
  (Classical.choose_spec existsUnique_root_psiTwoStarPrinted_Ioo.1).1.2

/-- Enclosure `0 < bohrRogosinskiPseudoAreaRootPrinted < 1 / 2000`. -/
theorem bohrRogosinskiPseudoAreaRootPrinted_bounds :
    0 < bohrRogosinskiPseudoAreaRootPrinted ∧ bohrRogosinskiPseudoAreaRootPrinted < 1 / 2000 :=
  existsUnique_root_psiTwoStarPrinted_Ioo.2 bohrRogosinskiPseudoAreaRootPrinted
    bohrRogosinskiPseudoAreaRootPrinted_mem_Ioo
    psiTwoStarPrinted_bohrRogosinskiPseudoAreaRootPrinted

/-- With the printed typo `psiTwoStarPrinted`, the resulting weight $\mu$ at
`bohrRogosinskiPseudoAreaRootPrinted` is strictly less than `8`. -/
theorem printed_mu_lt_eight :
    polyE1 bohrRogosinskiPseudoAreaRootPrinted /
      (128 * (1 + bohrRogosinskiPseudoAreaRootPrinted) ^ 3 *
        polyE2 bohrRogosinskiPseudoAreaRootPrinted) < 8 := by
  obtain ⟨hlo, hhi⟩ := bohrRogosinskiPseudoAreaRootPrinted_bounds
  obtain ⟨hsl, hsh⟩ := sqrt17_bounds
  have hm {c : ℝ} (hc : c ≤ 0) (k : ℕ) : c * bohrRogosinskiPseudoAreaRootPrinted ^ k ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc (pow_nonneg hlo.le k)
  have hE1_hi : polyE1 bohrRogosinskiPseudoAreaRootPrinted < 3992 := by
    dsimp only [polyE1]
    have nn {c : ℝ} (hc : 0 ≤ c) (k : ℕ) := term_bounds_nonneg hc le_rfl hlo.le hhi.le k
    have b1 := nn (show 0 ≤ 8 * (-1166421 + 282995 * Real.sqrt 17) by linarith) 1
    have b2 := nn (show 0 ≤ 2287452 - 554244 * Real.sqrt 17 by linarith) 2
    have h3 := hm (show 16 * (-974531 + 236341 * Real.sqrt 17) ≤ 0 by linarith) 3
    have h4 := hm (show -40 * (-181177 + 43951 * Real.sqrt 17) ≤ 0 by linarith) 4
    have h5 := hm (show 88788654 - 21534594 * Real.sqrt 17 ≤ 0 by linarith) 5
    have h6 := hm (show 7 * (-2416805 + 586147 * Real.sqrt 17) ≤ 0 by linarith) 6
    have h7 := hm (show 32 * (-3664887 + 888865 * Real.sqrt 17) ≤ 0 by linarith) 7
    have h8 := hm (show 36 * (-1952633 + 473583 * Real.sqrt 17) ≤ 0 by linarith) 8
    rw [pow_one] at b1
    linarith only [hsl, hsh, b1.2, b2.2, h3, h4, h5, h6, h7, h8]
  have hE2_lo : 4.07 < polyE2 bohrRogosinskiPseudoAreaRootPrinted := by
    dsimp only [polyE2]
    have np {c : ℝ} (hc : c ≤ 0) (k : ℕ) := term_bounds_nonpos hc le_rfl hlo.le hhi.le k
    have b1 := np (show -33442 + 8110 * Real.sqrt 17 ≤ 0 by linarith) 1
    have b2 := np (show -3 * (-36847 + 8937 * Real.sqrt 17) ≤ 0 by linarith) 2
    have b3 := np (show 7 * (-11351 + 2753 * Real.sqrt 17) ≤ 0 by linarith) 3
    rw [pow_one] at b1
    linarith only [hsl, hsh, b1.1, b2.1, b3.1]
  have hpow : (1 : ℝ) < (1 + bohrRogosinskiPseudoAreaRootPrinted) ^ 3 :=
    one_lt_pow₀ (by linarith) (by norm_num)
  have hden : 520 < 128 * (1 + bohrRogosinskiPseudoAreaRootPrinted) ^ 3 *
      polyE2 bohrRogosinskiPseudoAreaRootPrinted := by nlinarith
  exact (div_lt_iff₀ (by linarith)).mpr (by linarith)

/-- With the printed weight from `psiTwoStarPrinted`, `pseudoAreaMajorant` stays strictly below
`1` everywhere on `[0, 1) × [0, r₀]`. -/
theorem pseudoAreaMajorant_printed_lt_one {a r : ℝ} (ha : a ∈ Ico 0 1)
    (hr : r ∈ Icc 0 bohrRogosinskiSharpRadius) :
    pseudoAreaMajorant (polyE1 bohrRogosinskiPseudoAreaRootPrinted /
      (128 * (1 + bohrRogosinskiPseudoAreaRootPrinted) ^ 3 *
        polyE2 bohrRogosinskiPseudoAreaRootPrinted)) a r < 1 := by
  let muPr := polyE1 bohrRogosinskiPseudoAreaRootPrinted /
    (128 * (1 + bohrRogosinskiPseudoAreaRootPrinted) ^ 3 *
      polyE2 bohrRogosinskiPseudoAreaRootPrinted)
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · rw [pseudoAreaMajorant_def]
    simp only [zero_add, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, mul_zero, div_one]
    exact ha.2
  · have hmu_lt : muPr < bohrRogosinskiPseudoAreaMu :=
      printed_mu_lt_eight.trans (by linarith [bohrRogosinskiPseudoAreaMu_bounds.1])
    have hden := one_sub_sq_mul_pos ha hr.1 (hr.2.trans_lt bohrRogosinskiSharpRadius_lt_one)
    have hy_pos : 0 < (r ^ 2 * (1 - a ^ 2) ^ 2 / ((1 - r ^ 2) * (1 - r ^ 2 * a ^ 4))) ^ 2 := by
      have h1a2 : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
      positivity
    have hlt : pseudoAreaMajorant muPr a r <
        pseudoAreaMajorant bohrRogosinskiPseudoAreaMu a r := by
      rw [pseudoAreaMajorant_def, pseudoAreaMajorant_def]; nlinarith
    exact hlt.trans_le (pseudoAreaMajorant_le_one ⟨ha.1, ha.2.le⟩ hr)

/-- At `a = 0`, `polyE3 bohrRogosinskiPseudoAreaMu 0 < 3052`, refuting the printed estimate
`E_3(0) = 4287.01`. -/
theorem polyE3_at_zero_lt : polyE3 bohrRogosinskiPseudoAreaMu 0 < 3052 := by
  rw [polyE3_apply, polyL_apply]
  obtain ⟨hlo, hhi⟩ := sqrt17_bounds
  have hmu := bohrRogosinskiPseudoAreaMu_bounds.1
  have hL0 : 0 < 3580 - 868 * Real.sqrt 17 := by linarith
  have hmul : 128 * 16.0824 * (3580 - 868 * Real.sqrt 17) <
      128 * bohrRogosinskiPseudoAreaMu * (3580 - 868 * Real.sqrt 17) := by
    nlinarith
  linarith

end Papers.arxiv_2512_04768
