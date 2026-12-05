module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Halina Wiśniewska, "Some inequalities for
   Gurland's ratio of the gamma functions", arXiv:2512.07028,
   https://arxiv.org/abs/2512.07028. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gurland's Ratio, Modified Ratio, and Hurwitz Zeta Series

Core definitions and elementary properties for Halina Wiśniewska, *"Some inequalities for Gurland's
ratio of the gamma functions"* (`arXiv:2512.07028`), defining Gurland's classical ratio
`\mathcal{G}(x, y)`, the modified Gurland ratio `\mathcal{G}_\star(x, y)`, the real two-variable
Hurwitz zeta series `\zeta(a, x)`, the Weierstrass product factors `G_n(x, y)` and series terms
`c_n`, partial sums `S_m(x, y)`, logarithmic remainders `R_m(x, y)`, error bounds `\varepsilon_m`,
uniform integral bounds `V_m(x, y)`, and convergence ratio `Q(x, y)`, together with positivity,
symmetry, diagonal vanishing, Hurwitz zeta continuity/monotonicity/special value `\zeta(2, 1)`,
and the integral test estimate used in Corollary 1.

## Main declarations

* `Papers.arxiv_2512_07028.gurlandRatio`, `Papers.arxiv_2512_07028.gurlandRatio_def`,
  `Papers.arxiv_2512_07028.gurlandRatio_self`, `Papers.arxiv_2512_07028.gurlandRatio_symm`,
  `Papers.arxiv_2512_07028.gurlandRatio_pos`:
  classical Gurland ratio `\Gamma(x)\Gamma(y) / \Gamma((x+y)/2)^2`.
* `Papers.arxiv_2512_07028.gurlandStarRatio`, `Papers.arxiv_2512_07028.gurlandStarRatio_def`,
  `Papers.arxiv_2512_07028.gurlandStarRatio_self`,
  `Papers.arxiv_2512_07028.gurlandStarRatio_symm`,
  `Papers.arxiv_2512_07028.gurlandStarRatio_pos`,
  `Papers.arxiv_2512_07028.gurlandStarRatio_eq_mul_gurlandRatio`:
  modified Gurland ratio `\Gamma(1+x)\Gamma(1+y) / \Gamma(1+(x+y)/2)^2`.
* `Papers.arxiv_2512_07028.hurwitzZetaReal`, `Papers.arxiv_2512_07028.hurwitzZetaReal_def`,
  `Papers.arxiv_2512_07028.summable_hurwitzZetaReal`,
  `Papers.arxiv_2512_07028.hasSum_hurwitzZetaReal`,
  `Papers.arxiv_2512_07028.hurwitzZetaReal_pos`,
  `Papers.arxiv_2512_07028.tsum_pnat_inv_add_pow_eq_hurwitzZetaReal`,
  `Papers.arxiv_2512_07028.hurwitzZetaReal_two_one`,
  `Papers.arxiv_2512_07028.continuousOn_hurwitzZetaReal_one_add`,
  `Papers.arxiv_2512_07028.strictAntiOn_hurwitzZetaReal_one_add`:
  real Hurwitz zeta series `\sum_{n=0}^\infty (n + x)^{-a}`, summability, positivity, special value
  `\zeta(2, 1) = \pi^2 / 6`, and continuity and strict antitonicity of `t \mapsto \zeta(2, 1+t)`.
* `Papers.arxiv_2512_07028.gurlandFactor`, `Papers.arxiv_2512_07028.gurlandFactor_def`,
  `Papers.arxiv_2512_07028.gurlandFactor_self`, `Papers.arxiv_2512_07028.gurlandFactor_symm`,
  `Papers.arxiv_2512_07028.gurlandRatioCoeff`,
  `Papers.arxiv_2512_07028.gurlandRatioCoeff_def`,
  `Papers.arxiv_2512_07028.gurlandRatioCoeff_self`,
  `Papers.arxiv_2512_07028.gurlandRatioCoeff_symm`,
  `Papers.arxiv_2512_07028.gurlandExcessTerm`,
  `Papers.arxiv_2512_07028.gurlandExcessTerm_def`,
  `Papers.arxiv_2512_07028.gurlandExcessTerm_self`,
  `Papers.arxiv_2512_07028.gurlandExcessTerm_symm`,
  `Papers.arxiv_2512_07028.gurlandFactor_eq_one_sub_inv`,
  `Papers.arxiv_2512_07028.gurlandFactor_eq_one_add_excessTerm`,
  `Papers.arxiv_2512_07028.gurlandFactor_pos`, `Papers.arxiv_2512_07028.gurlandFactor_ge_one`,
  `Papers.arxiv_2512_07028.gurlandRatioCoeff_nonneg`,
  `Papers.arxiv_2512_07028.gurlandRatioCoeff_pos_of_ne`,
  `Papers.arxiv_2512_07028.gurlandRatioCoeff_lt_one`,
  `Papers.arxiv_2512_07028.gurlandRatioCoeff_div_one_sub`,
  `Papers.arxiv_2512_07028.gurlandExcessTerm_nonneg`,
  `Papers.arxiv_2512_07028.gurlandExcessTerm_pos_of_ne`,
  `Papers.arxiv_2512_07028.gurlandExcessTerm_le_inv_add_sqrt_sq`:
  infinite-product factors `G_n(x, y)` and series coefficients `c_n(x, y)` and `B_n(x, y)`.
* `Papers.arxiv_2512_07028.gurlandLogPartialSum`,
  `Papers.arxiv_2512_07028.gurlandLogPartialSum_def`,
  `Papers.arxiv_2512_07028.gurlandLogPartialSum_self`,
  `Papers.arxiv_2512_07028.gurlandLogPartialSum_symm`,
  `Papers.arxiv_2512_07028.gurlandLogPartialSum_two`,
  `Papers.arxiv_2512_07028.gurlandLogRemainder`,
  `Papers.arxiv_2512_07028.gurlandLogRemainder_def`,
  `Papers.arxiv_2512_07028.gurlandLogRemainder_self`,
  `Papers.arxiv_2512_07028.gurlandLogRemainder_symm`,
  `Papers.arxiv_2512_07028.gurlandErrorBound`,
  `Papers.arxiv_2512_07028.gurlandErrorBound_def`,
  `Papers.arxiv_2512_07028.gurlandErrorBound_self`,
  `Papers.arxiv_2512_07028.gurlandErrorBound_symm`, `Papers.arxiv_2512_07028.gurlandRatioQ`,
  `Papers.arxiv_2512_07028.gurlandRatioQ_def`, `Papers.arxiv_2512_07028.gurlandRatioQ_self`,
  `Papers.arxiv_2512_07028.gurlandRatioQ_symm`, `Papers.arxiv_2512_07028.gurlandRatioQ_nonneg`,
  `Papers.arxiv_2512_07028.gurlandUnifBound`,
  `Papers.arxiv_2512_07028.gurlandUnifBound_def`,
  `Papers.arxiv_2512_07028.gurlandUnifBound_self`,
  `Papers.arxiv_2512_07028.gurlandUnifBound_symm`,
  `Papers.arxiv_2512_07028.summable_inv_mul_add_pow`,
  `Papers.arxiv_2512_07028.tsum_pnat_inv_add_pow_le`:
  expansion partial sums, remainders, error bounds, convergence ratio `Q(x, y)`, and the
  integral-test bound on `\sum_{n=1}^\infty (n + \sqrt{xy})^{-2m}`.

## Source correspondence

* `Inequalities_for_Gurlands_ratio.tex` (`arXiv:2512.07028`):
  - Eq. `(\ref{iloraz-Gurlanda})` (l. 65): `Papers.arxiv_2512_07028.gurlandRatio`.
  - Eq. `(\ref{iloraz-Gurlanda-1})` (l. 71): `Papers.arxiv_2512_07028.gurlandStarRatio`.
  - Eq. `(\ref{def-zeta})` (l. 82): `Papers.arxiv_2512_07028.hurwitzZetaReal`.
  - Eqs. `(\ref{p1})`, `(\ref{p2})`, `(\ref{k3})`, `(\ref{k4})`, `(\ref{p4})`, `(\ref{p6})`:
    `Papers.arxiv_2512_07028.gurlandStarRatio_eq_mul_gurlandRatio`,
    `Papers.arxiv_2512_07028.gurlandFactor`, `Papers.arxiv_2512_07028.gurlandRatioCoeff`,
    `Papers.arxiv_2512_07028.gurlandFactor_eq_one_sub_inv`,
    `Papers.arxiv_2512_07028.gurlandRatioCoeff_div_one_sub`.
  - Eq. `(\ref{dwie-gw})`, Corollary `\ref{wn1}`, and Corollary `\ref{wn2}` proof:
    `Papers.arxiv_2512_07028.gurlandLogPartialSum`,
    `Papers.arxiv_2512_07028.gurlandLogRemainder`,
    `Papers.arxiv_2512_07028.gurlandErrorBound`, `Papers.arxiv_2512_07028.gurlandRatioQ`,
    `Papers.arxiv_2512_07028.gurlandUnifBound`, `Papers.arxiv_2512_07028.gurlandExcessTerm`,
    `Papers.arxiv_2512_07028.tsum_pnat_inv_add_pow_le`.
-/

public section

namespace Papers.arxiv_2512_07028

open Filter Finset MeasureTheory Set Topology

/-! ### Classical and Modified Gurland Ratios -/

/-- Classical Gurland ratio $\mathcal{G}(x, y) = \frac{\Gamma(x)\Gamma(y)}{\Gamma^2((x+y)/2)}$. -/
noncomputable def gurlandRatio (x y : ℝ) : ℝ :=
  Real.Gamma x * Real.Gamma y / Real.Gamma ((x + y) / 2) ^ 2

/-- Definitional unfolding of `gurlandRatio`. -/
theorem gurlandRatio_def (x y : ℝ) :
    gurlandRatio x y = Real.Gamma x * Real.Gamma y / Real.Gamma ((x + y) / 2) ^ 2 := by
  rfl

@[simp, grind =]
theorem gurlandRatio_self {x : ℝ} (hx : ∀ k : ℕ, x ≠ -(k : ℝ)) : gurlandRatio x x = 1 := by
  rw [gurlandRatio_def, show (x + x) / 2 = x by ring, ← sq]
  exact div_self (pow_ne_zero 2 (Real.Gamma_ne_zero hx))

theorem gurlandRatio_symm (x y : ℝ) : gurlandRatio x y = gurlandRatio y x := by
  rw [gurlandRatio_def, gurlandRatio_def, mul_comm (Real.Gamma x), add_comm x y]

/-- Positivity of `gurlandRatio` on the positive orthant `x > 0, y > 0`. -/
theorem gurlandRatio_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < gurlandRatio x y := by
  rw [gurlandRatio_def]
  have hΓx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hΓy : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy
  have hΓm : 0 < Real.Gamma ((x + y) / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Modified Gurland ratio
$\mathcal{G}_\star(x, y) = \frac{\Gamma(1+x)\Gamma(1+y)}{\Gamma^2(1 + (x+y)/2)}$. -/
noncomputable def gurlandStarRatio (x y : ℝ) : ℝ :=
  Real.Gamma (1 + x) * Real.Gamma (1 + y) / Real.Gamma (1 + (x + y) / 2) ^ 2

/-- Definitional unfolding of `gurlandStarRatio`. -/
theorem gurlandStarRatio_def (x y : ℝ) :
    gurlandStarRatio x y =
      Real.Gamma (1 + x) * Real.Gamma (1 + y) / Real.Gamma (1 + (x + y) / 2) ^ 2 := by
  rfl

@[simp, grind =]
theorem gurlandStarRatio_self {x : ℝ} (hx : ∀ k : ℕ, 1 + x ≠ -(k : ℝ)) :
    gurlandStarRatio x x = 1 := by
  rw [gurlandStarRatio_def, show 1 + (x + x) / 2 = 1 + x by ring, ← sq]
  exact div_self (pow_ne_zero 2 (Real.Gamma_ne_zero hx))

theorem gurlandStarRatio_symm (x y : ℝ) : gurlandStarRatio x y = gurlandStarRatio y x := by
  rw [gurlandStarRatio_def, gurlandStarRatio_def, mul_comm (Real.Gamma (1 + x)), add_comm x y]

/-- Positivity of `gurlandStarRatio` for `1 + x > 0` and `1 + y > 0` (in particular
for all `x, y > 0`). -/
theorem gurlandStarRatio_pos {x y : ℝ} (hx : 0 < 1 + x) (hy : 0 < 1 + y) :
    0 < gurlandStarRatio x y := by
  rw [gurlandStarRatio_def]
  have hΓx : 0 < Real.Gamma (1 + x) := Real.Gamma_pos_of_pos hx
  have hΓy : 0 < Real.Gamma (1 + y) := Real.Gamma_pos_of_pos hy
  have hΓm : 0 < Real.Gamma (1 + (x + y) / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Functional-equation identity linking the modified and classical Gurland ratios:
$\mathcal{G}_\star(x, y) = \frac{4xy}{(x + y)^2}\mathcal{G}(x, y)$ whenever $x, y, x + y \neq 0$. -/
theorem gurlandStarRatio_eq_mul_gurlandRatio {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x + y ≠ 0) :
    gurlandStarRatio x y = 4 * x * y / (x + y) ^ 2 * gurlandRatio x y := by
  have hm : (x + y) / 2 ≠ 0 := div_ne_zero hxy two_ne_zero
  rw [gurlandStarRatio_def, gurlandRatio_def, add_comm 1 x, add_comm 1 y, add_comm 1 ((x + y) / 2),
    Real.Gamma_add_one hx, Real.Gamma_add_one hy, Real.Gamma_add_one hm]
  field_simp
  ring

/-! ### Real Hurwitz Zeta Series -/

/-- Real two-variable Hurwitz zeta series
$\zeta(a, x) = \sum_{n=0}^{\infty} (n + x)^{-a}$. -/
noncomputable def hurwitzZetaReal (a x : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + x) ^ (-a)

/-- Definitional unfolding of `hurwitzZetaReal`. -/
theorem hurwitzZetaReal_def (a x : ℝ) :
    hurwitzZetaReal a x = ∑' n : ℕ, ((n : ℝ) + x) ^ (-a) := by
  rfl

/-- Summability of the real Hurwitz zeta series for exponent `a > 1` and shift `x > 0`. -/
theorem summable_hurwitzZetaReal {a x : ℝ} (ha : 1 < a) (hx : 0 < x) :
    Summable fun n : ℕ ↦ ((n : ℝ) + x) ^ (-a) := by
  rw [← summable_nat_add_iff 1]
  have hps : Summable fun n : ℕ ↦ (n : ℝ) ^ (-a) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine (hps.comp_injective (add_left_injective 1)).of_nonneg_of_le ?_ ?_
  · intro n
    exact Real.rpow_nonneg (by positivity) (-a)
  · intro n
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- Series representation of `hurwitzZetaReal` for `a > 1` and `x > 0`. -/
theorem hasSum_hurwitzZetaReal {a x : ℝ} (ha : 1 < a) (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + x) ^ (-a)) (hurwitzZetaReal a x) :=
  (summable_hurwitzZetaReal ha hx).hasSum

/-- Strict positivity of `hurwitzZetaReal` for `a > 1` and `x > 0`. -/
theorem hurwitzZetaReal_pos {a x : ℝ} (ha : 1 < a) (hx : 0 < x) :
    0 < hurwitzZetaReal a x := by
  rw [hurwitzZetaReal_def]
  have h0 : 0 < (((0 : ℕ) : ℝ) + x) ^ (-a) := by
    simpa using Real.rpow_pos_of_pos hx (-a)
  exact lt_of_lt_of_le h0
    ((summable_hurwitzZetaReal ha hx).le_tsum 0 (fun _ _ ↦ Real.rpow_nonneg (by positivity) _))

/-- Connection between the `ℕ+`-indexed reciprocal-power sum $\sum_{n=1}^{\infty} (n + z)^{-2k}$
and `hurwitzZetaReal (2 * k) (1 + z)`. -/
theorem tsum_pnat_inv_add_pow_eq_hurwitzZetaReal (k : ℕ) (z : ℝ) :
    (∑' n : ℕ+, (((n : ℕ) : ℝ) + z) ^ (-(2 * (k : ℝ)))) =
      hurwitzZetaReal (2 * (k : ℝ)) (1 + z) := by
  rw [hurwitzZetaReal_def,
    show (∑' n : ℕ+, (((n : ℕ) : ℝ) + z) ^ (-(2 * (k : ℝ)))) =
        ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + z) ^ (-(2 * (k : ℝ))) from
      tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ ((n : ℝ) + z) ^ (-(2 * (k : ℝ))))]
  refine tsum_congr fun n ↦ ?_
  push_cast
  ring_nf

/-- Special value $\zeta(2, 1) = \frac{\pi^2}{6}$. -/
theorem hurwitzZetaReal_two_one : hurwitzZetaReal 2 1 = Real.pi ^ 2 / 6 := by
  have hz : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr (by simpa using hasSum_zeta_two)
    simpa [one_div] using h
  rw [hurwitzZetaReal_def]
  refine (hz.congr_fun fun n ↦ ?_).tsum_eq
  rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    one_div]
  push_cast
  ring_nf

/-- Continuity of `t ↦ hurwitzZetaReal a (1 + t)` on `[0, ∞)` for any `a > 1`. -/
theorem continuousOn_hurwitzZetaReal_one_add {a : ℝ} (ha : 1 < a) :
    ContinuousOn (fun t : ℝ ↦ hurwitzZetaReal a (1 + t)) (Ici 0) := by
  have hsum_u : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-a) :=
    summable_hurwitzZetaReal ha one_pos
  have hcont : ∀ n : ℕ, ContinuousOn (fun t : ℝ ↦ ((n : ℝ) + (1 + t)) ^ (-a)) (Ici 0) := by
    intro n
    refine ContinuousOn.rpow_const ?_ (fun t ht ↦ Or.inl ?_)
    · exact (continuous_const.add (continuous_const.add continuous_id)).continuousOn
    · have ht0 : 0 ≤ t := mem_Ici.mp ht
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbound : ∀ (n : ℕ) (t : ℝ), t ∈ Ici (0 : ℝ) →
      ‖((n : ℝ) + (1 + t)) ^ (-a)‖ ≤ ((n : ℝ) + 1) ^ (-a) := by
    intro n t ht
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  simpa only [hurwitzZetaReal_def] using continuousOn_tsum hcont hsum_u hbound

/-- Strict antitonicity of `t ↦ hurwitzZetaReal a (1 + t)` on `(-1, ∞)` for any `a > 1`. -/
theorem strictAntiOn_hurwitzZetaReal_one_add {a : ℝ} (ha : 1 < a) :
    StrictAntiOn (fun t : ℝ ↦ hurwitzZetaReal a (1 + t)) (Ioi (-1)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have h1t₁ : 0 < 1 + t₁ := by linarith [mem_Ioi.mp ht₁]
  have h1t₂ : 0 < 1 + t₂ := by linarith [mem_Ioi.mp ht₂]
  simp only [hurwitzZetaReal_def]
  refine Summable.tsum_lt_tsum_of_nonneg (i := 0) ?_ ?_ ?_ (summable_hurwitzZetaReal ha h1t₁)
  · intro n
    exact Real.rpow_nonneg (by positivity) (-a)
  · intro n
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  · simp only [Nat.cast_zero, zero_add]
    exact Real.rpow_lt_rpow_of_neg h1t₁ (by linarith) (by linarith)

/-! ### Weierstrass Product Factors and Expansion Coefficients -/

/-- Infinite-product factor
$G_n(x, y) = \frac{\left(1 + \frac{x+y}{2n}\right)^2}
{\left(1 + \frac{x}{n}\right)\left(1 + \frac{y}{n}\right)}$
indexed by $n \in \mathbb{N}^+$. -/
noncomputable def gurlandFactor (n : ℕ+) (x y : ℝ) : ℝ :=
  (1 + (x + y) / (2 * (n : ℝ))) ^ 2 / ((1 + x / (n : ℝ)) * (1 + y / (n : ℝ)))

/-- Definitional unfolding of `gurlandFactor`. -/
theorem gurlandFactor_def (n : ℕ+) (x y : ℝ) :
    gurlandFactor n x y =
      (1 + (x + y) / (2 * (n : ℝ))) ^ 2 / ((1 + x / (n : ℝ)) * (1 + y / (n : ℝ))) := by
  rfl

@[simp, grind =]
theorem gurlandFactor_self (n : ℕ+) {x : ℝ} (hx : 1 + x / (n : ℝ) ≠ 0) :
    gurlandFactor n x x = 1 := by
  rw [gurlandFactor_def, show (x + x) / (2 * (n : ℝ)) = x / (n : ℝ) by ring, ← sq]
  exact div_self (pow_ne_zero 2 hx)

theorem gurlandFactor_symm (n : ℕ+) (x y : ℝ) : gurlandFactor n x y = gurlandFactor n y x := by
  rw [gurlandFactor_def, gurlandFactor_def, add_comm x y, mul_comm (1 + x / (n : ℝ))]

/-- Expansion term
$c_n(x, y) = \frac{\left(\frac{x-y}{2}\right)^2}{\left(n + \frac{x+y}{2}\right)^2}$
indexed by $n \in \mathbb{N}^+$. -/
noncomputable def gurlandRatioCoeff (n : ℕ+) (x y : ℝ) : ℝ :=
  ((x - y) / 2) ^ 2 / ((n : ℝ) + (x + y) / 2) ^ 2

/-- Definitional unfolding of `gurlandRatioCoeff`. -/
theorem gurlandRatioCoeff_def (n : ℕ+) (x y : ℝ) :
    gurlandRatioCoeff n x y = ((x - y) / 2) ^ 2 / ((n : ℝ) + (x + y) / 2) ^ 2 := by
  rfl

@[simp, grind =]
theorem gurlandRatioCoeff_self (n : ℕ+) (x : ℝ) : gurlandRatioCoeff n x x = 0 := by
  simp [gurlandRatioCoeff_def]

theorem gurlandRatioCoeff_symm (n : ℕ+) (x y : ℝ) :
    gurlandRatioCoeff n x y = gurlandRatioCoeff n y x := by
  rw [gurlandRatioCoeff_def, gurlandRatioCoeff_def, add_comm x y,
    show (x - y) / 2 = -((y - x) / 2) by ring, neg_sq]

/-- Excess term
$B_n(x, y) = \frac{\left(\frac{x-y}{2}\right)^2}{n^2 + n(x+y) + xy}$
appearing in $G_n(x, y) = 1 + B_n(x, y)$. -/
noncomputable def gurlandExcessTerm (n : ℕ+) (x y : ℝ) : ℝ :=
  ((x - y) / 2) ^ 2 / ((n : ℝ) ^ 2 + (n : ℝ) * (x + y) + x * y)

/-- Definitional unfolding of `gurlandExcessTerm`. -/
theorem gurlandExcessTerm_def (n : ℕ+) (x y : ℝ) :
    gurlandExcessTerm n x y = ((x - y) / 2) ^ 2 / ((n : ℝ) ^ 2 + (n : ℝ) * (x + y) + x * y) := by
  rfl

@[simp, grind =]
theorem gurlandExcessTerm_self (n : ℕ+) (x : ℝ) : gurlandExcessTerm n x x = 0 := by
  simp [gurlandExcessTerm_def]

theorem gurlandExcessTerm_symm (n : ℕ+) (x y : ℝ) :
    gurlandExcessTerm n x y = gurlandExcessTerm n y x := by
  rw [gurlandExcessTerm_def, gurlandExcessTerm_def, add_comm x y, mul_comm x y,
    show (x - y) / 2 = -((y - x) / 2) by ring, neg_sq]

/-- Positivity of `gurlandFactor` when `1 + x / n > 0` and `1 + y / n > 0`
(in particular for all `x, y > 0`). -/
theorem gurlandFactor_pos (n : ℕ+) {x y : ℝ} (hx : 0 < 1 + x / (n : ℝ))
    (hy : 0 < 1 + y / (n : ℝ)) : 0 < gurlandFactor n x y := by
  rw [gurlandFactor_def]
  have hm : 0 < 1 + (x + y) / (2 * (n : ℝ)) := by
    have havg : 1 + (x + y) / (2 * (n : ℝ)) = ((1 + x / (n : ℝ)) + (1 + y / (n : ℝ))) / 2 := by
      ring
    linarith
  positivity

theorem gurlandRatioCoeff_nonneg (n : ℕ+) (x y : ℝ) : 0 ≤ gurlandRatioCoeff n x y := by
  rw [gurlandRatioCoeff_def]
  positivity

theorem gurlandRatioCoeff_pos_of_ne (n : ℕ+) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    0 < gurlandRatioCoeff n x y := by
  rw [gurlandRatioCoeff_def]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hnum : (x - y) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) two_ne_zero
  positivity

/-- Upper bound `gurlandRatioCoeff n x y < 1` for all `x, y > 0`. -/
theorem gurlandRatioCoeff_lt_one (n : ℕ+) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    gurlandRatioCoeff n x y < 1 := by
  rw [gurlandRatioCoeff_def]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hden : 0 < ((n : ℝ) + (x + y) / 2) ^ 2 := by positivity
  rw [div_lt_one hden]
  nlinarith

/-- Reciprocal relation `G_n(x, y) = (1 - c_n(x, y))⁻¹` for `x, y > 0`. -/
theorem gurlandFactor_eq_one_sub_inv (n : ℕ+) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    gurlandFactor n x y = (1 - gurlandRatioCoeff n x y)⁻¹ := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have h1 : (n : ℝ) + (x + y) / 2 ≠ 0 := by positivity
  have h2 : ((n : ℝ) + x) * ((n : ℝ) + y) ≠ 0 := by positivity
  have hdiff : ((n : ℝ) + (x + y) / 2) ^ 2 - ((x - y) / 2) ^ 2 =
      ((n : ℝ) + x) * ((n : ℝ) + y) := by ring
  rw [gurlandRatioCoeff_def, one_sub_div (pow_ne_zero 2 h1), hdiff, inv_div, gurlandFactor_def]
  have hn0 : (n : ℝ) ≠ 0 := hn.ne'
  have hxn : 1 + x / (n : ℝ) = ((n : ℝ) + x) / (n : ℝ) := by field_simp
  have hyn : 1 + y / (n : ℝ) = ((n : ℝ) + y) / (n : ℝ) := by field_simp
  have hmn : 1 + (x + y) / (2 * (n : ℝ)) = ((n : ℝ) + (x + y) / 2) / (n : ℝ) := by field_simp
  rw [hxn, hyn, hmn]
  field_simp

/-- Quotient identity `c_n(x, y) / (1 - c_n(x, y)) = ((x - y) / 2)^2 / ((n + x) * (n + y))`
for `x, y > 0` (`(\ref{p6})` equality). -/
theorem gurlandRatioCoeff_div_one_sub (n : ℕ+) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    gurlandRatioCoeff n x y / (1 - gurlandRatioCoeff n x y) =
      ((x - y) / 2) ^ 2 / (((n : ℝ) + x) * ((n : ℝ) + y)) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  rw [gurlandRatioCoeff_def]
  have hden : (n : ℝ) + (x + y) / 2 ≠ 0 := by positivity
  have hdiff : ((n : ℝ) + (x + y) / 2) ^ 2 - ((x - y) / 2) ^ 2 =
      ((n : ℝ) + x) * ((n : ℝ) + y) := by ring
  rw [one_sub_div (pow_ne_zero 2 hden), hdiff, div_div_div_cancel_right₀ (pow_ne_zero 2 hden)]

/-- Excess representation `G_n(x, y) = 1 + B_n(x, y)` for `x, y > 0`. -/
theorem gurlandFactor_eq_one_add_excessTerm (n : ℕ+) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    gurlandFactor n x y = 1 + gurlandExcessTerm n x y := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hc : 1 - gurlandRatioCoeff n x y ≠ 0 :=
    sub_ne_zero.mpr (gurlandRatioCoeff_lt_one n hx hy).ne'
  rw [gurlandFactor_eq_one_sub_inv n hx hy, inv_eq_one_div,
    show 1 / (1 - gurlandRatioCoeff n x y) =
      1 + gurlandRatioCoeff n x y / (1 - gurlandRatioCoeff n x y) by field_simp; ring,
    gurlandRatioCoeff_div_one_sub n hx hy, gurlandExcessTerm_def]
  congr 2
  ring

theorem gurlandExcessTerm_nonneg (n : ℕ+) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ gurlandExcessTerm n x y := by
  rw [gurlandExcessTerm_def]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  positivity

theorem gurlandExcessTerm_pos_of_ne (n : ℕ+) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    0 < gurlandExcessTerm n x y := by
  rw [gurlandExcessTerm_def]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hnum : (x - y) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) two_ne_zero
  positivity

/-- Lower bound `gurlandFactor n x y ≥ 1` for `x, y > 0`. -/
theorem gurlandFactor_ge_one (n : ℕ+) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 ≤ gurlandFactor n x y := by
  rw [gurlandFactor_eq_one_add_excessTerm n hx hy]
  linarith [gurlandExcessTerm_nonneg n hx hy]

/-- Arithmetic-geometric mean inequality in the quadratic denominator form used in Corollary 1 and
Corollary 2: `((n : ℝ) + Real.sqrt (x * y)) ^ 2 ≤ ((n : ℝ) + x) * ((n : ℝ) + y)` for `x, y ≥ 0`
and every `n : ℝ` with `n ≥ 0`. -/
theorem add_sqrt_sq_le_add_mul_add {s x y : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (s + Real.sqrt (x * y)) ^ 2 ≤ (s + x) * (s + y) := by
  have hsq : Real.sqrt (x * y) ^ 2 = x * y := Real.sq_sqrt (mul_nonneg hx hy)
  have ham : 2 * Real.sqrt (x * y) ≤ x + y := two_mul_le_add_of_sq_le_mul hx hy hsq.le
  nlinarith

/-- Strict version of `add_sqrt_sq_le_add_mul_add` when `0 < s`, `0 ≤ x`, `0 ≤ y`, and `x ≠ y`. -/
theorem add_sqrt_sq_lt_add_mul_add {s x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hne : x ≠ y) : (s + Real.sqrt (x * y)) ^ 2 < (s + x) * (s + y) := by
  have hsq_pos : 0 < (Real.sqrt x - Real.sqrt y) ^ 2 := by
    refine sq_pos_of_ne_zero ?_
    intro h
    have heq : Real.sqrt x = Real.sqrt y := sub_eq_zero.mp h
    have := congrArg (· ^ 2) heq
    rw [Real.sq_sqrt hx, Real.sq_sqrt hy] at this
    exact hne this
  have ham : 2 * Real.sqrt (x * y) < x + y := by
    rw [Real.sqrt_mul hx]
    linarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
  have hsq : Real.sqrt (x * y) ^ 2 = x * y := Real.sq_sqrt (mul_nonneg hx hy)
  nlinarith

/-- Upper bound `gurlandExcessTerm n x y ≤ ((x - y) / 2)^2 / (n + √(xy))^2` for `x, y > 0`. -/
theorem gurlandExcessTerm_le_inv_add_sqrt_sq (n : ℕ+) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    gurlandExcessTerm n x y ≤ ((x - y) / 2) ^ 2 * ((n : ℝ) + Real.sqrt (x * y)) ^ (-(2 : ℝ)) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  rw [gurlandExcessTerm_def, Real.rpow_neg (by positivity),
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv]
  have hmul : ((n : ℝ) ^ 2 + (n : ℝ) * (x + y) + x * y) = ((n : ℝ) + x) * ((n : ℝ) + y) := by
    ring
  rw [hmul]
  refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
  exact add_sqrt_sq_le_add_mul_add hn.le hx.le hy.le

/-! ### Partial Sums, Remainders, Error Bounds, and Integral Test -/

/-- Partial sum of the logarithmic expansion in Theorem 1 (`\ref{dwie-gw}`) and Corollary 1:
$S_m(x, y) = \sum_{k=1}^{m-1} \frac{1}{k} \left(\frac{x-y}{2}\right)^{2k}
\zeta\left(2k, 1 + \frac{x+y}{2}\right)$. -/
noncomputable def gurlandLogPartialSum (m : ℕ) (x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 m,
    (1 / (k : ℝ)) * ((x - y) / 2) ^ (2 * k) * hurwitzZetaReal (2 * (k : ℝ)) (1 + (x + y) / 2)

/-- Definitional unfolding of `gurlandLogPartialSum`. -/
theorem gurlandLogPartialSum_def (m : ℕ) (x y : ℝ) :
    gurlandLogPartialSum m x y =
      ∑ k ∈ Finset.Ico 1 m,
        (1 / (k : ℝ)) * ((x - y) / 2) ^ (2 * k) *
          hurwitzZetaReal (2 * (k : ℝ)) (1 + (x + y) / 2) := by
  rfl

@[simp, grind =]
theorem gurlandLogPartialSum_self (m : ℕ) (x : ℝ) : gurlandLogPartialSum m x x = 0 := by
  rw [gurlandLogPartialSum_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk0 : 2 * k ≠ 0 := by
    have := (Finset.mem_Ico.mp hk).1
    omega
  simp [hk0]

theorem gurlandLogPartialSum_symm (m : ℕ) (x y : ℝ) :
    gurlandLogPartialSum m x y = gurlandLogPartialSum m y x := by
  rw [gurlandLogPartialSum_def, gurlandLogPartialSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_comm x y, show (x - y) / 2 = -((y - x) / 2) by ring, pow_mul, neg_sq, ← pow_mul]

/-- Value at $m = 2$:
$S_2(x, y) = \left(\frac{x-y}{2}\right)^2 \zeta\left(2, 1 + \frac{x+y}{2}\right)$. -/
theorem gurlandLogPartialSum_two (x y : ℝ) :
    gurlandLogPartialSum 2 x y =
      ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + (x + y) / 2) := by
  rw [gurlandLogPartialSum_def, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]
  simp

/-- Remainder of the `m`-term finite expansion in Theorem 1:
$R_m(x, y) = \ln \mathcal{G}_\star(x, y) - S_m(x, y)$. -/
noncomputable def gurlandLogRemainder (m : ℕ) (x y : ℝ) : ℝ :=
  Real.log (gurlandStarRatio x y) - gurlandLogPartialSum m x y

/-- Definitional unfolding of `gurlandLogRemainder`. -/
theorem gurlandLogRemainder_def (m : ℕ) (x y : ℝ) :
    gurlandLogRemainder m x y = Real.log (gurlandStarRatio x y) - gurlandLogPartialSum m x y := by
  rfl

@[simp, grind =]
theorem gurlandLogRemainder_self (m : ℕ) {x : ℝ} (hx : ∀ k : ℕ, 1 + x ≠ -(k : ℝ)) :
    gurlandLogRemainder m x x = 0 := by
  simp [gurlandLogRemainder_def, hx]

theorem gurlandLogRemainder_symm (m : ℕ) (x y : ℝ) :
    gurlandLogRemainder m x y = gurlandLogRemainder m y x := by
  rw [gurlandLogRemainder_def, gurlandLogRemainder_def, gurlandStarRatio_symm,
    gurlandLogPartialSum_symm]

/-- Remainder upper bound in Theorem 1:
$\varepsilon_m(x, y) = \frac{1}{m}\left(\frac{x-y}{2}\right)^{2m}
\sum_{n=1}^{\infty} \frac{1}{(n + x)^m (n + y)^m}$. -/
noncomputable def gurlandErrorBound (m : ℕ) (x y : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ((x - y) / 2) ^ (2 * m) *
    ∑' n : ℕ+, ((((n : ℕ) : ℝ) + x) ^ m * (((n : ℕ) : ℝ) + y) ^ m)⁻¹

/-- Definitional unfolding of `gurlandErrorBound`. -/
theorem gurlandErrorBound_def (m : ℕ) (x y : ℝ) :
    gurlandErrorBound m x y =
      (1 / (m : ℝ)) * ((x - y) / 2) ^ (2 * m) *
        ∑' n : ℕ+, ((((n : ℕ) : ℝ) + x) ^ m * (((n : ℕ) : ℝ) + y) ^ m)⁻¹ := by
  rfl

@[simp, grind =]
theorem gurlandErrorBound_self {m : ℕ} (hm : 1 ≤ m) (x : ℝ) : gurlandErrorBound m x x = 0 := by
  have hm0 : 2 * m ≠ 0 := by omega
  simp [gurlandErrorBound_def, hm0]

theorem gurlandErrorBound_symm (m : ℕ) (x y : ℝ) :
    gurlandErrorBound m x y = gurlandErrorBound m y x := by
  rw [gurlandErrorBound_def, gurlandErrorBound_def]
  have hxy : ((x - y) / 2) ^ (2 * m) = ((y - x) / 2) ^ (2 * m) := by
    rw [show (x - y) / 2 = -((y - x) / 2) by ring, pow_mul, neg_sq, ← pow_mul]
  rw [hxy]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [mul_comm ((((n : ℕ) : ℝ) + x) ^ m)]

/-- Convergence ratio $Q(x, y) = \frac{|x - y|}{2(1 + \sqrt{xy})}$
from Corollary 1 (`\ref{wn1}`). -/
noncomputable def gurlandRatioQ (x y : ℝ) : ℝ :=
  |x - y| / (2 * (1 + Real.sqrt (x * y)))

/-- Definitional unfolding of `gurlandRatioQ`. -/
theorem gurlandRatioQ_def (x y : ℝ) :
    gurlandRatioQ x y = |x - y| / (2 * (1 + Real.sqrt (x * y))) := by
  rfl

@[simp, grind =]
theorem gurlandRatioQ_self (x : ℝ) : gurlandRatioQ x x = 0 := by
  simp [gurlandRatioQ_def]

theorem gurlandRatioQ_symm (x y : ℝ) : gurlandRatioQ x y = gurlandRatioQ y x := by
  rw [gurlandRatioQ_def, gurlandRatioQ_def, abs_sub_comm, mul_comm x y]

theorem gurlandRatioQ_nonneg (x y : ℝ) : 0 ≤ gurlandRatioQ x y := by
  rw [gurlandRatioQ_def]
  have hs : 0 ≤ Real.sqrt (x * y) := Real.sqrt_nonneg _
  positivity

/-- Uniform integral-test remainder bound $V_m(x, y)$ from Corollary 1 (`\ref{wn1}`):
$V_m(x, y) = \frac{1}{m}\left(\frac{|x - y|}{2(1 + \sqrt{xy})}\right)^{2m}
\left(1 + \frac{1 + \sqrt{xy}}{2m - 1}\right)$. -/
noncomputable def gurlandUnifBound (m : ℕ) (x y : ℝ) : ℝ :=
  (1 / (m : ℝ)) * gurlandRatioQ x y ^ (2 * m) * (1 + (1 + Real.sqrt (x * y)) / (2 * (m : ℝ) - 1))

/-- Definitional unfolding of `gurlandUnifBound`. -/
theorem gurlandUnifBound_def (m : ℕ) (x y : ℝ) :
    gurlandUnifBound m x y =
      (1 / (m : ℝ)) * gurlandRatioQ x y ^ (2 * m) *
        (1 + (1 + Real.sqrt (x * y)) / (2 * (m : ℝ) - 1)) := by
  rfl

@[simp, grind =]
theorem gurlandUnifBound_self {m : ℕ} (hm : 1 ≤ m) (x : ℝ) : gurlandUnifBound m x x = 0 := by
  have hm0 : 2 * m ≠ 0 := by omega
  simp [gurlandUnifBound_def, hm0]

theorem gurlandUnifBound_symm (m : ℕ) (x y : ℝ) :
    gurlandUnifBound m x y = gurlandUnifBound m y x := by
  rw [gurlandUnifBound_def, gurlandUnifBound_def, gurlandRatioQ_symm, mul_comm x y]

/-- Summability of $\sum_{n=1}^{\infty} (n + x)^{-m}(n + y)^{-m}$ for $m \ge 1$ and $x, y > 0$. -/
theorem summable_inv_mul_add_pow {m : ℕ} (hm : 1 ≤ m) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Summable fun n : ℕ+ ↦ ((((n : ℕ) : ℝ) + x) ^ m * (((n : ℕ) : ℝ) + y) ^ m)⁻¹ := by
  refine (summable_pnat_iff_summable_succ
    (f := fun n : ℕ ↦ (((n : ℝ) + x) ^ m * ((n : ℝ) + y) ^ m)⁻¹)).mpr ?_
  have h2m : (1 : ℝ) < (2 * m : ℕ) := by exact_mod_cast show 1 < 2 * m by omega
  have h1s : 0 < 1 + Real.sqrt (x * y) := by linarith [Real.sqrt_nonneg (x * y)]
  refine (summable_hurwitzZetaReal h2m h1s).of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpow : ((((n : ℝ) + 1) + Real.sqrt (x * y)) ^ 2) ^ m ≤
      ((((n : ℝ) + 1) + x) * (((n : ℝ) + 1) + y)) ^ m :=
    pow_le_pow_left₀ (by positivity) (add_sqrt_sq_le_add_mul_add hn1.le hx.le hy.le) m
  have hlhs : ((((n + 1 : ℕ) : ℝ) + x) ^ m * (((n + 1 : ℕ) : ℝ) + y) ^ m)⁻¹ ≤
      ((n : ℝ) + (1 + Real.sqrt (x * y))) ^ (-((2 * m : ℕ) : ℝ)) := by
    rw [← mul_pow, Real.rpow_neg (by positivity), Real.rpow_natCast, pow_mul]
    have heq : (n : ℝ) + (1 + Real.sqrt (x * y)) = ((n : ℝ) + 1) + Real.sqrt (x * y) := by ring
    rw [heq]
    refine inv_anti₀ (by positivity) ?_
    simpa [Nat.cast_add, Nat.cast_one] using hpow
  simpa using hlhs

/-- Integral test estimate from Corollary 1 (`\ref{pp1}`): for `m ≥ 1` and `s ≥ 0`,
$$\sum_{n=1}^{\infty} \frac{1}{(n + s)^{2m}} \le
\frac{1}{(1 + s)^{2m}} + \frac{1}{(2m - 1)(1 + s)^{2m - 1}}.$$ -/
theorem tsum_pnat_inv_add_pow_le {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 ≤ s) :
    (∑' n : ℕ+, (((n : ℕ) : ℝ) + s) ^ (-(2 * (m : ℝ)))) ≤
      1 / (1 + s) ^ (2 * m) + 1 / ((2 * (m : ℝ) - 1) * (1 + s) ^ (2 * m - 1)) := by
  have hm_ge2 : (2 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast show 2 ≤ 2 * m by omega
  have h1s : 0 < 1 + s := by linarith
  have ha : -(2 * (m : ℝ)) < -1 := by linarith
  have hanti : AntitoneOn (fun t : ℝ ↦ (t + (1 + s)) ^ (-(2 * (m : ℝ)))) (Ici (0 : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ hle
    exact Real.rpow_le_rpow_of_nonpos (by linarith [mem_Ici.mp ht₁]) (by linarith) (by linarith)
  have hint : IntegrableOn (fun t : ℝ ↦ (t + (1 + s)) ^ (-(2 * (m : ℝ)))) (Ioi (0 : ℝ)) :=
    integrableOn_add_rpow_Ioi_of_lt ha (by linarith : -(1 + s) < 0)
  have htest := hanti.tsum_add_one_le_integral hint (fun t ht ↦
    Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _)
  have hval : ∫ t in Ioi (0 : ℝ), (t + (1 + s)) ^ (-(2 * (m : ℝ))) =
      1 / ((2 * (m : ℝ) - 1) * (1 + s) ^ (2 * m - 1)) := by
    have ha1 : -(2 * (m : ℝ)) + 1 ≠ 0 := by linarith
    have hd : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun u : ℝ ↦ (u + (1 + s)) ^ (-(2 * (m : ℝ)) + 1) / (-(2 * (m : ℝ)) + 1))
          ((t + (1 + s)) ^ (-(2 * (m : ℝ)))) t := by
      intro t ht
      have hpos : t + (1 + s) ≠ 0 := by linarith [mem_Ici.mp ht]
      have h1 := (((hasDerivAt_id' t).add_const (1 + s)).rpow_const
        (Or.inl hpos) (p := -(2 * (m : ℝ)) + 1)).div_const (-(2 * (m : ℝ)) + 1)
      simpa [add_sub_cancel_right, one_mul, mul_div_cancel_left₀ _ ha1] using h1
    have ht_lim : Tendsto
        (fun u : ℝ ↦ (u + (1 + s)) ^ (-(2 * (m : ℝ)) + 1) / (-(2 * (m : ℝ)) + 1)) atTop (𝓝 0) := by
      have hlim0 : Tendsto (fun u : ℝ ↦ u ^ (-(2 * (m : ℝ) - 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith : 0 < 2 * (m : ℝ) - 1)
      have hlim1 : Tendsto (fun u : ℝ ↦ (u + (1 + s)) ^ (-(2 * (m : ℝ)) + 1)) atTop (𝓝 0) := by
        simpa [Function.comp_def, show -(2 * (m : ℝ) - 1) = -(2 * (m : ℝ)) + 1 by ring] using
          hlim0.comp (tendsto_id.atTop_add tendsto_const_nhds)
      simpa using hlim1.div_const (-(2 * (m : ℝ)) + 1)
    have hint_eq := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint ht_lim
    rw [hint_eq, zero_add, zero_sub]
    have hpow : (1 + s) ^ (-(2 * (m : ℝ)) + 1) = ((1 + s) ^ (2 * m - 1))⁻¹ := by
      have hexp : -(2 * (m : ℝ)) + 1 = -((2 * m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
        push_cast
        ring
      rw [hexp, Real.rpow_neg h1s.le, Real.rpow_natCast]
    rw [hpow]
    have hm1 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
    have hs1 : (1 + s) ^ (2 * m - 1) ≠ 0 := pow_ne_zero _ h1s.ne'
    field_simp [hm1, hs1]
    ring
  have hsum_full : Summable fun n : ℕ ↦ ((n : ℝ) + (1 + s)) ^ (-(2 * (m : ℝ))) :=
    summable_hurwitzZetaReal (by linarith : (1 : ℝ) < 2 * (m : ℝ)) h1s
  rw [show (∑' n : ℕ+, (((n : ℕ) : ℝ) + s) ^ (-(2 * (m : ℝ)))) =
      ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + s) ^ (-(2 * (m : ℝ))) from
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ ((n : ℝ) + s) ^ (-(2 * (m : ℝ))))]
  have hsplit : (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + s) ^ (-(2 * (m : ℝ)))) =
      (1 + s) ^ (-(2 * (m : ℝ))) +
        ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + (1 + s)) ^ (-(2 * (m : ℝ))) := by
    have heq1 : (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) + s) ^ (-(2 * (m : ℝ)))) =
        fun n : ℕ ↦ ((n : ℝ) + (1 + s)) ^ (-(2 * (m : ℝ))) := by
      ext n; push_cast; ring_nf
    rw [heq1, hsum_full.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one]
  rw [hsplit]
  have h0_eq : (1 + s) ^ (-(2 * (m : ℝ))) = 1 / (1 + s) ^ (2 * m) := by
    rw [Real.rpow_neg h1s.le, show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, one_div]
  rw [h0_eq, ← hval]
  exact add_le_add le_rfl htest

end Papers.arxiv_2512_07028
