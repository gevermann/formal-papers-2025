module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourav Banerjee, "Generalized Jensen's
   inequality motivated from thermodynamics", arXiv:2507.12206,
   https://arxiv.org/abs/2507.12206. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2507_12206.EquilibriumIntegral

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Inequality Applications of the Equilibrium-Temperature Integral Theorem

This module formalizes the applications section of Gourav Banerjee,
*"Generalized Jensen's inequality motivated from thermodynamics"* (`arXiv:2507.12206`),
under standard Lean axioms. Every inequality is derived directly from the unique
equilibrium-temperature characterization and monotone-weight integral inequalities established in
`Papers.arxiv_2507_12206.EquilibriumIntegral` by specializing the thermal capacity family `f_i`
and monotone weight `g`.

Specifically, we formalize:

1. **Weighted arithmetic and geometric means as equilibrium temperatures**:
   * For constant positive capacities `f_i(u) = c_i`, the equilibrium temperature equals the
     weighted arithmetic mean `weightedArithMean c x = (∑ i, c i * x i) / ∑ i, c i`.
   * For inverse-temperature capacities `f_i(u) = c_i / u`, the equilibrium temperature equals the
     weighted geometric mean `weightedGeomMean c x = (∏ i, x i ^ c i) ^ (1 / ∑ i, c i)`.
2. **Differentiable Jensen's inequality**:
   * Taking `f_i(u) = λ_i` and `g = deriv F` recovers Jensen's inequality for differentiable
     convex and concave functions `F` on `(0, ∞)`, and by translation on all of `ℝ`, without any
     auxiliary `C¹` continuity hypothesis on `deriv F`.
3. **Weighted AM-GM inequality**:
   * Taking `f_i(u) = c_i` and `g(u) = 1 / u` (directly via non-negativity and strict positivity
     of thermodynamic entropy production) yields `weightedGeomMean c x ≤ weightedArithMean c x`,
     with strict inequality whenever two entries differ.
4. **Weighted `p`-th power mean inequalities**:
   * Taking `f_i(u) = c_i` and `g(u) = u ^ (p - 1)` yields
     `weightedArithMean c (fun i ↦ x i ^ p) ≤ weightedArithMean c x ^ p` for `p ∈ (0, 1)` and
     `weightedArithMean c x ^ p ≤ weightedArithMean c (fun i ↦ x i ^ p)` for `1 < p`.
5. **Non-Jensen weighted geometric-mean and logarithmic-ratio inequalities**:
   * Taking `f_i(u) = c_i / u` and `g(u) = k * u ^ k / (u ^ k + c₀)` (`c₀ ≥ 0`, `k ∈ ℝ`) yields
     `(weightedGeomMean c x ^ k + c₀) ^ (∑ i, c i) ≤ ∏ i, (x i ^ k + c₀) ^ c i`.
   * Taking `f_i(u) = c_i / u` and `g(u) = (1 - log u) / u` compares `log (GM) / GM` against the
     weighted arithmetic mean of `log x_i / x_i` on `(0, e²]` and `[e², ∞)`.
   * Taking `f_i(u) = c_i` and `g(u) = (1 - log u) / u²` compares `log (AM) / AM` against the
     weighted arithmetic mean of `log x_i / x_i` on `(0, e ^ (3 / 2)]` and `[e ^ (3 / 2), ∞)`
     (hence also on `(e², ∞)`).

## Main declarations

* `Papers.arxiv_2507_12206.weightedArithMean`, `Papers.arxiv_2507_12206.weightedGeomMean`:
  weighted arithmetic and geometric means over a finite index type.
* `Papers.arxiv_2507_12206.equilibriumTemp_const_eq_weightedArithMean`,
  `Papers.arxiv_2507_12206.equilibriumTemp_div_eq_weightedGeomMean`: identifications of constant
  and `c_i / u` equilibrium temperatures with `weightedArithMean` and `weightedGeomMean`.
* `Papers.arxiv_2507_12206.jensen_convexOn_Ioi_of_differentiableOn`,
  `Papers.arxiv_2507_12206.jensen_concaveOn_Ioi_of_differentiableOn`,
  `Papers.arxiv_2507_12206.jensen_convexOn_univ_of_differentiable`,
  `Papers.arxiv_2507_12206.jensen_concaveOn_univ_of_differentiable`: differentiable Jensen
  inequalities on `(0, ∞)` and `ℝ`.
* `Papers.arxiv_2507_12206.weightedGeomMean_le_weightedArithMean`,
  `Papers.arxiv_2507_12206.weightedGeomMean_lt_weightedArithMean`: non-strict and strict
  weighted AM-GM inequalities from thermodynamic entropy production.
* `Papers.arxiv_2507_12206.weightedArithMean_rpow_le_rpow_weightedArithMean`,
  `Papers.arxiv_2507_12206.rpow_weightedArithMean_le_weightedArithMean_rpow`: weighted `p`-th
  power mean inequalities for `p ∈ (0, 1)` and `1 < p`.
* `Papers.arxiv_2507_12206.rpow_weightedGeomMean_add_rpow_le_prod`: shifted power-product
  inequality for the weighted geometric mean.
* `Papers.arxiv_2507_12206.weightedArithMean_log_div_le_log_weightedGeomMean_div`,
  `Papers.arxiv_2507_12206.log_weightedGeomMean_div_le_weightedArithMean_log_div`:
  `log (GM) / GM` inequalities on `(0, e²)` and `(e², ∞)`.
* `Papers.arxiv_2507_12206.weightedArithMean_log_div_le_log_weightedArithMean_div`,
  `Papers.arxiv_2507_12206.log_weightedArithMean_div_le_weightedArithMean_log_div`:
  `log (AM) / AM` inequalities on `(0, e ^ (3 / 2))`, `(e ^ (3 / 2), ∞)` (via
  `log_weightedArithMean_div_le_weightedArithMean_log_div_of_exp_three_halves`), and `(e², ∞)`.
* `Papers.arxiv_2507_12206.duplicated_weight_gm_integral_counterexample`,
  `Papers.arxiv_2507_12206.am_log_div_ge_counterexample_on_Ioo_exp_two`: explicit counterexamples
  illustrating the two minor typographical discrepancies noted below.

## Source correspondence

* Section 3.1, *Proving Jensen's inequality for a differentiable function* (`main.tex`,
  lines 180–196): `equilibriumTemp_const_eq_weightedArithMean`,
  `sum_integral_const_mul_deriv_eq`, `jensen_convexOn_Ioi_of_differentiableOn`,
  `jensen_concaveOn_Ioi_of_differentiableOn`, `jensen_convexOn_univ_of_differentiable`,
  `jensen_concaveOn_univ_of_differentiable`, `jensen_convexOn_fin`, `jensen_concaveOn_fin`.
* Section 3.2, *AM-GM-HM inequality* (`main.tex`, lines 199–215):
  `weightedGeomMean_le_weightedArithMean`, `weightedGeomMean_lt_weightedArithMean`,
  `weightedGeomMean_le_weightedArithMean_fin`.
* Section 3.3, *`p`-th power inequality* (`main.tex`, lines 231–241):
  `sum_integral_rpow_sub_one_nonneg`, `weightedArithMean_rpow_le_rpow_weightedArithMean`,
  `sum_integral_rpow_sub_one_nonpos`, `rpow_weightedArithMean_le_weightedArithMean_rpow`,
  `weightedArithMean_rpow_le_rpow_weightedArithMean_fin`,
  `rpow_weightedArithMean_le_weightedArithMean_rpow_fin`.
* Section 3.4, *Some other inequalities* (`main.tex`, lines 267–309):
  `equilibriumTemp_div_eq_weightedGeomMean`, `monotoneOn_mul_rpow_div_rpow_add`,
  `sum_integral_gm_rpow_div_nonpos`, `rpow_weightedGeomMean_add_rpow_le_prod`,
  `hasDerivAt_one_sub_log_div`, `strictAntiOn_one_sub_log_div_Ioc`,
  `strictMonoOn_one_sub_log_div_Ici`, `sum_integral_one_sub_log_div_sq_gm_nonneg`,
  `weightedArithMean_log_div_le_log_weightedGeomMean_div`,
  `log_weightedGeomMean_div_le_weightedArithMean_log_div`,
  `hasDerivAt_one_sub_log_div_sq`, `strictAntiOn_one_sub_log_div_sq_Ioc`,
  `strictMonoOn_one_sub_log_div_sq_Ici`,
  `weightedArithMean_log_div_le_log_weightedArithMean_div`,
  `log_weightedArithMean_div_le_weightedArithMean_log_div_of_exp_three_halves`,
  `log_weightedArithMean_div_le_weightedArithMean_log_div`.

## Formalization notes

Two minor typographical discrepancies in Section 3.4 of `arXiv:2507.12206` (`main.tex`) are
recorded with explicit counterexamples and repaired statements:

1. **Duplicated `c_i` factor in the intermediate integral on line 279**: For `f_i(x) = c_i / x`
   and `g(x) = k x^k / (x^k + c_0)` (`c_0 ≥ 0`), the product `f_i(x) g(x)` equals
   `c_i k x^{k - 1} / (x^k + c_0)`, so the monotone-weight integral inequality gives
   `∑_i c_i ∫_{x_i}^{x_{GM}} k x^{k - 1} / (x^k + c_0) dx ≤ 0` (`sum_integral_gm_rpow_div_nonpos`),
   which exponentiates to the paper's stated conclusion
   `(x_{GM}^k + c_0)^{C_T} ≤ ∏_i (x_i^k + c_0)^{c_i}` (`rpow_weightedGeomMean_add_rpow_le_prod`).
   On line 279, `c_i` appears both outside and inside the integral; with `c_i^2` weights the
   displayed sum need not be non-positive, as witnessed by `c = (3, 1)`, `x = (1, 16)`, `k = 1`,
   `c_0 = 1` (`duplicated_weight_gm_integral_counterexample`).
2. **Interval endpoint `e^2` carried over on line 306**: Lines 302–304 correctly compute that
   `g(x) = (1 - log x) / x^2` satisfies `g'(x) < 0` on `(0, e^{3/2})` and `g'(x) > 0` on
   `(e^{3/2}, ∞)`, noting that the inequality flips across `e^{3/2}`, whereas lines 306–307 retain
   the intervals `(0, e^2)` and `(e^2, ∞)` from lines 299–300. On `(0, e^2)`, the inequality on
   line 306 fails for `c = (1, 1)` and `x = (5, 6) ⊂ (e^{3/2}, e^2)`
   (`am_log_div_ge_counterexample_on_Ioo_exp_two`), while the sharp lower-interval inequality holds
   on `(0, e^{3/2}]` (`weightedArithMean_log_div_le_log_weightedArithMean_div_of_mem_Ioc`) and the
   upper-interval inequality holds sharply on `[e^{3/2}, ∞)` and therefore also on `(e^2, ∞)`
   (`log_weightedArithMean_div_le_weightedArithMean_log_div`).
-/

public section

namespace Papers.arxiv_2507_12206

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ### 1. Weighted Arithmetic and Geometric Means and Equilibrium-Temperature Bridges -/

/-- Weighted arithmetic mean `(∑ i, c i * x i) / ∑ i, c i` of a finite family `x : ι → ℝ` with
weights `c : ι → ℝ`. -/
noncomputable def weightedArithMean {ι : Type*} [Fintype ι] (c x : ι → ℝ) : ℝ :=
  (∑ i, c i * x i) / ∑ i, c i

/-- Unfolding identity for `weightedArithMean`. -/
lemma weightedArithMean_def {ι : Type*} [Fintype ι] (c x : ι → ℝ) :
    weightedArithMean c x = (∑ i, c i * x i) / ∑ i, c i := by
  rfl

/-- Evaluation of `weightedArithMean` as a quotient of finite sums. -/
@[simp, grind =]
lemma weightedArithMean_apply {ι : Type*} [Fintype ι] (c x : ι → ℝ) :
    weightedArithMean c x = (∑ i, c i * x i) / ∑ i, c i := by
  rfl

/-- Weighted geometric mean `(∏ i, x i ^ c i) ^ (1 / ∑ i, c i)` of a finite family `x : ι → ℝ` with
weights `c : ι → ℝ`. -/
noncomputable def weightedGeomMean {ι : Type*} [Fintype ι] (c x : ι → ℝ) : ℝ :=
  (∏ i, x i ^ c i) ^ (1 / ∑ i, c i)

/-- Unfolding identity for `weightedGeomMean`. -/
lemma weightedGeomMean_def {ι : Type*} [Fintype ι] (c x : ι → ℝ) :
    weightedGeomMean c x = (∏ i, x i ^ c i) ^ (1 / ∑ i, c i) := by
  rfl

/-- Evaluation of `weightedGeomMean` as a power of a finite product. -/
@[simp, grind =]
lemma weightedGeomMean_apply {ι : Type*} [Fintype ι] (c x : ι → ℝ) :
    weightedGeomMean c x = (∏ i, x i ^ c i) ^ (1 / ∑ i, c i) := by
  rfl

private lemma sum_weights_pos {ι : Type*} [Fintype ι] [Nonempty ι] {c : ι → ℝ}
    (hc : ∀ i, 0 < c i) :
    0 < ∑ i, c i :=
  Finset.sum_pos (fun i _ ↦ hc i) Finset.univ_nonempty

private lemma uIcc_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ u ∈ uIcc a b, 0 < u :=
  fun _ hu ↦ lt_of_lt_of_le (lt_min ha hb) hu.1

private lemma continuousOn_const_cap {ι : Type*} (c : ι → ℝ) (i : ι) :
    ContinuousOn (fun _ : ℝ ↦ c i) (Ioi 0) :=
  continuousOn_const

private lemma pos_const_cap {ι : Type*} {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι) :
    ∀ u ∈ Ioi (0 : ℝ), 0 < c i :=
  fun _ _ ↦ hc i

private lemma continuousOn_div_cap {ι : Type*} (c : ι → ℝ) (i : ι) :
    ContinuousOn (fun u : ℝ ↦ c i / u) (Ioi 0) :=
  continuousOn_const.div continuousOn_id fun _ hu ↦ ne_of_gt hu

private lemma pos_div_cap {ι : Type*} {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι) :
    ∀ u ∈ Ioi (0 : ℝ), 0 < c i / u :=
  fun _ hu ↦ div_pos (hc i) hu

private lemma strictMono_pos_fin {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx0 : 0 < x 0) (hx_mono : StrictMono x) :
    ∀ i, 0 < x i :=
  fun i ↦ lt_of_lt_of_le hx0 (hx_mono.monotone (Fin.zero_le i))

private lemma integral_div_eq_mul_log_sub {c a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in a..b, c / u = c * (Real.log b - Real.log a) := by
  have hd : ∀ u ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ c * Real.log t) (c / u) u := by
    intro u hu
    rw [div_eq_mul_inv]
    exact (Real.hasDerivAt_log (uIcc_pos ha hb u hu).ne').const_mul c
  have hint : IntervalIntegrable (fun u : ℝ ↦ c / u) volume a b :=
    (continuousOn_const.div continuousOn_id fun u hu ↦
      (uIcc_pos ha hb u hu).ne').intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

/-- The weighted arithmetic mean of positive numbers with positive weights over a nonempty finite
index set is strictly positive. -/
theorem weightedArithMean_pos {ι : Type*} [Fintype ι] [Nonempty ι] {c x : ι → ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 < x i) :
    0 < weightedArithMean c x :=
  div_pos (Finset.sum_pos (fun i _ ↦ mul_pos (hc i) (hx i)) Finset.univ_nonempty)
    (sum_weights_pos hc)

/-- Logarithm of the weighted geometric mean of positive reals with positive weights:
`Real.log (weightedGeomMean c x) = (∑ i, c i * Real.log (x i)) / ∑ i, c i`. -/
theorem log_weightedGeomMean {ι : Type*} [Fintype ι] [Nonempty ι] {c x : ι → ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 < x i) :
    Real.log (weightedGeomMean c x) = (∑ i, c i * Real.log (x i)) / ∑ i, c i := by
  have hsum : (∑ i, c i) ≠ 0 := (sum_weights_pos hc).ne'
  have hprod_pos : 0 < ∏ i, x i ^ c i :=
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) (c i)
  rw [eq_div_iff hsum, weightedGeomMean_def, Real.log_rpow hprod_pos,
    Real.log_prod fun i _ ↦ (Real.rpow_pos_of_pos (hx i) (c i)).ne']
  have hlogs : ∑ i, Real.log (x i ^ c i) = ∑ i, c i * Real.log (x i) :=
    Finset.sum_congr rfl fun i _ ↦ Real.log_rpow (hx i) (c i)
  rw [hlogs, one_div_mul_eq_div, div_mul_cancel₀ _ hsum]

/-- For constant positive thermal capacities `f i u = c i` and positive initial temperatures `x i`,
the unique equilibrium temperature equals the weighted arithmetic mean `weightedArithMean c x`. -/
theorem equilibriumTemp_const_eq_weightedArithMean {ι : Type*} [Fintype ι] [Nonempty ι]
    {c x : ι → ℝ} (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 < x i) :
    equilibriumTemp (fun i _ ↦ c i) x = weightedArithMean c x := by
  rw [equilibriumTemp_eq_iff (continuousOn_const_cap c) (pos_const_cap hc) hx]
  refine ⟨weightedArithMean_pos hc hx, ?_⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum : (∑ i, c i) ≠ 0 := (sum_weights_pos hc).ne'
  have hcomm : ∑ i, x i * c i = ∑ i, c i * x i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) (c i)
  rw [hcomm, weightedArithMean_def, div_mul_cancel₀ _ hsum, sub_self]

/-- For inverse-temperature thermal capacities `f i u = c i / u` (`c i > 0`) and positive initial
temperatures `x i`, the unique equilibrium temperature equals `weightedGeomMean c x`. -/
theorem equilibriumTemp_div_eq_weightedGeomMean {ι : Type*} [Fintype ι] [Nonempty ι]
    {c x : ι → ℝ} (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 < x i) :
    equilibriumTemp (fun i u ↦ c i / u) x = weightedGeomMean c x := by
  rw [equilibriumTemp_eq_iff (continuousOn_div_cap c) (pos_div_cap hc) hx]
  have hx₀_pos : 0 < weightedGeomMean c x := by
    rw [weightedGeomMean_def]
    exact Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) (c i)) _
  refine ⟨hx₀_pos, ?_⟩
  have hint : ∀ i ∈ Finset.univ, ∫ u in x i..weightedGeomMean c x, c i / u =
      c i * Real.log (weightedGeomMean c x) - c i * Real.log (x i) := by
    intro i _
    rw [integral_div_eq_mul_log_sub (hx i) hx₀_pos, mul_sub]
  rw [Finset.sum_congr rfl hint, Finset.sum_sub_distrib, ← Finset.sum_mul,
    log_weightedGeomMean hc hx, mul_div_cancel₀ _ (sum_weights_pos hc).ne', sub_self]

/-- The weighted geometric mean of positive numbers with positive weights over a nonempty finite
index set is strictly positive. -/
theorem weightedGeomMean_pos {ι : Type*} [Fintype ι] [Nonempty ι] {c x : ι → ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 < x i) :
    0 < weightedGeomMean c x := by
  rw [← equilibriumTemp_div_eq_weightedGeomMean hc hx]
  exact equilibriumTemp_pos (continuousOn_div_cap c) (pos_div_cap hc) hx

/-- If all positive entries `x i` belong to a convex set `s ⊆ ℝ` and all weights `c i` are
positive, then `weightedArithMean c x ∈ s`. -/
theorem weightedArithMean_mem_of_convex {ι : Type*} [Fintype ι] [Nonempty ι]
    {c x : ι → ℝ} {s : Set ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 < x i)
    (hs : Convex ℝ s) (hx_mem : ∀ i, x i ∈ s) :
    weightedArithMean c x ∈ s := by
  rw [← equilibriumTemp_const_eq_weightedArithMean hc hx]
  exact equilibriumTemp_mem_of_convex (continuousOn_const_cap c) (pos_const_cap hc) hx hs hx_mem

/-- If all positive entries `x i` belong to a convex set `s ⊆ ℝ` and all weights `c i` are
positive, then `weightedGeomMean c x ∈ s`. -/
theorem weightedGeomMean_mem_of_convex {ι : Type*} [Fintype ι] [Nonempty ι]
    {c x : ι → ℝ} {s : Set ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 < x i)
    (hs : Convex ℝ s) (hx_mem : ∀ i, x i ∈ s) :
    weightedGeomMean c x ∈ s := by
  rw [← equilibriumTemp_div_eq_weightedGeomMean hc hx]
  exact equilibriumTemp_mem_of_convex (continuousOn_div_cap c) (pos_div_cap hc) hx hs hx_mem

/-! ### 2. Jensen's Inequality for Differentiable Convex and Concave Functions -/

/-- Fundamental-theorem-of-calculus identity for weighted derivative integrals on `(0, ∞)`: if `F`
is differentiable on `(0, ∞)` and `deriv F` is interval-integrable between each `x i > 0` and
`x₀ > 0`, then `∑ i, ∫ u in x i..x₀, lam i * deriv F u = ∑ i, lam i * (F x₀ - F (x i))`. -/
theorem sum_integral_const_mul_deriv_eq {ι : Type*} [Fintype ι]
    {lam x : ι → ℝ} {F : ℝ → ℝ} {x₀ : ℝ}
    (hx : ∀ i, 0 < x i) (hx₀ : 0 < x₀)
    (hF_diff : DifferentiableOn ℝ F (Ioi 0))
    (hF_int : ∀ i, IntervalIntegrable (deriv F) volume (x i) x₀) :
    ∑ i, ∫ u in x i..x₀, lam i * deriv F u = ∑ i, lam i * (F x₀ - F (x i)) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  have hd : ∀ u ∈ uIcc (x i) x₀, HasDerivAt F (deriv F u) u := fun u hu ↦
    ((hF_diff u (uIcc_pos (hx i) hx₀ u hu)).differentiableAt
      (isOpen_Ioi.mem_nhds (uIcc_pos (hx i) hx₀ u hu))).hasDerivAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hF_int i)]

/-- Jensen's inequality on `(0, ∞)` for a differentiable convex function `F`, proved from the
monotone-weight equilibrium integral inequality with constant capacities `lam i` and `g = deriv F`:
`F (weightedArithMean lam x) ≤ weightedArithMean lam (F ∘ x)`. -/
theorem jensen_convexOn_Ioi_of_differentiableOn {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam x : ι → ℝ} {F : ℝ → ℝ}
    (hlam : ∀ i, 0 < lam i) (hx : ∀ i, 0 < x i)
    (hF_conv : ConvexOn ℝ (Ioi 0) F) (hF_diff : DifferentiableOn ℝ F (Ioi 0)) :
    F (weightedArithMean lam x) ≤ weightedArithMean lam (F ∘ x) := by
  let x₀ := weightedArithMean lam x
  have hx₀_pos : 0 < x₀ := weightedArithMean_pos hlam hx
  have hmono : MonotoneOn (deriv F) (Ioi 0) :=
    hF_conv.monotoneOn_deriv fun u hu ↦
      (hF_diff u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)
  have hineq := sum_integral_mul_nonpos_of_monotoneOn
    (continuousOn_const_cap lam) (pos_const_cap hlam) hx (convex_Ioi 0) hx hmono
  rw [equilibriumTemp_const_eq_weightedArithMean hlam hx] at hineq
  have hint : ∀ i, IntervalIntegrable (deriv F) volume (x i) x₀ := fun i ↦
    (hmono.mono (uIcc_pos (hx i) hx₀_pos)).intervalIntegrable
  rw [sum_integral_const_mul_deriv_eq hx hx₀_pos hF_diff hint] at hineq
  have hsub : ∑ i, lam i * (F x₀ - F (x i)) =
      (∑ i, lam i) * F x₀ - ∑ i, lam i * F (x i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hsub, sub_nonpos] at hineq
  rw [weightedArithMean_def lam (F ∘ x), le_div_iff₀ (sum_weights_pos hlam)]
  simpa only [Function.comp_apply, mul_comm] using hineq

/-- Jensen's inequality on `(0, ∞)` for a differentiable concave function `F`, proved from the
antitone-weight equilibrium integral inequality with constant capacities `lam i` and `g = deriv F`:
`weightedArithMean lam (F ∘ x) ≤ F (weightedArithMean lam x)`. -/
theorem jensen_concaveOn_Ioi_of_differentiableOn {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam x : ι → ℝ} {F : ℝ → ℝ}
    (hlam : ∀ i, 0 < lam i) (hx : ∀ i, 0 < x i)
    (hF_conc : ConcaveOn ℝ (Ioi 0) F) (hF_diff : DifferentiableOn ℝ F (Ioi 0)) :
    weightedArithMean lam (F ∘ x) ≤ F (weightedArithMean lam x) := by
  let x₀ := weightedArithMean lam x
  have hx₀_pos : 0 < x₀ := weightedArithMean_pos hlam hx
  have hanti : AntitoneOn (deriv F) (Ioi 0) :=
    hF_conc.antitoneOn_deriv fun u hu ↦
      (hF_diff u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)
  have hineq := sum_integral_mul_nonneg_of_antitoneOn
    (continuousOn_const_cap lam) (pos_const_cap hlam) hx (convex_Ioi 0) hx hanti
  rw [equilibriumTemp_const_eq_weightedArithMean hlam hx] at hineq
  have hint : ∀ i, IntervalIntegrable (deriv F) volume (x i) x₀ := fun i ↦
    (hanti.mono (uIcc_pos (hx i) hx₀_pos)).intervalIntegrable
  rw [sum_integral_const_mul_deriv_eq hx hx₀_pos hF_diff hint] at hineq
  have hsub : ∑ i, lam i * (F x₀ - F (x i)) =
      (∑ i, lam i) * F x₀ - ∑ i, lam i * F (x i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hsub, sub_nonneg] at hineq
  rw [weightedArithMean_def, div_le_iff₀ (sum_weights_pos hlam)]
  simpa only [Function.comp_apply, mul_comm] using hineq

private lemma weightedArithMean_add_const {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam x : ι → ℝ} (hlam : ∀ i, 0 < lam i) (δ : ℝ) :
    weightedArithMean lam (fun i ↦ x i + δ) = weightedArithMean lam x + δ := by
  have hsum : (∑ i, lam i) ≠ 0 := (sum_weights_pos hlam).ne'
  rw [weightedArithMean_def, weightedArithMean_def]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [add_div, mul_div_cancel_left₀ δ hsum]

/-- Global differentiable Jensen's inequality on `ℝ` for a convex function `F`, derived from
`jensen_convexOn_Ioi_of_differentiableOn` by positive translation of arbitrary real nodes `x i`. -/
theorem jensen_convexOn_univ_of_differentiable {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam x : ι → ℝ} {F : ℝ → ℝ}
    (hlam : ∀ i, 0 < lam i)
    (hF_conv : ConvexOn ℝ univ F) (hF_diff : Differentiable ℝ F) :
    F (weightedArithMean lam x) ≤ weightedArithMean lam (F ∘ x) := by
  obtain ⟨imin, _, hmin⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  let δ : ℝ := 1 - x imin
  let y : ι → ℝ := fun i ↦ x i + δ
  have hy : ∀ i, 0 < y i := fun i ↦ by
    have hle := hmin i (Finset.mem_univ i)
    change 0 < x i + (1 - x imin)
    linarith
  let G : ℝ → ℝ := F ∘ fun u ↦ u + -δ
  have hG_conv : ConvexOn ℝ (Ioi 0) G :=
    (hF_conv.translate_left (-δ)).subset (subset_univ _) (convex_Ioi 0)
  have hG_diff : DifferentiableOn ℝ G (Ioi 0) :=
    (hF_diff.comp (differentiable_id.add (differentiable_const (-δ)))).differentiableOn
  have hjen := jensen_convexOn_Ioi_of_differentiableOn hlam hy hG_conv hG_diff
  have hlhs : G (weightedArithMean lam y) = F (weightedArithMean lam x) := by
    change F (weightedArithMean lam y + -δ) = F (weightedArithMean lam x)
    rw [weightedArithMean_add_const hlam δ, add_neg_cancel_right]
  have hrhs : G ∘ y = F ∘ x := by
    funext i
    change F (x i + δ + -δ) = F (x i)
    rw [add_neg_cancel_right]
  rwa [hlhs, hrhs] at hjen

/-- Global differentiable Jensen's inequality on `ℝ` for a concave function `F`, derived from
`jensen_concaveOn_Ioi_of_differentiableOn` by positive translation of arbitrary real nodes `x i`. -/
theorem jensen_concaveOn_univ_of_differentiable {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam x : ι → ℝ} {F : ℝ → ℝ}
    (hlam : ∀ i, 0 < lam i)
    (hF_conc : ConcaveOn ℝ univ F) (hF_diff : Differentiable ℝ F) :
    weightedArithMean lam (F ∘ x) ≤ F (weightedArithMean lam x) := by
  obtain ⟨imin, _, hmin⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  let δ : ℝ := 1 - x imin
  let y : ι → ℝ := fun i ↦ x i + δ
  have hy : ∀ i, 0 < y i := fun i ↦ by
    have hle := hmin i (Finset.mem_univ i)
    change 0 < x i + (1 - x imin)
    linarith
  let G : ℝ → ℝ := F ∘ fun u ↦ u + -δ
  have hG_conc : ConcaveOn ℝ (Ioi 0) G :=
    (hF_conc.translate_left (-δ)).subset (subset_univ _) (convex_Ioi 0)
  have hG_diff : DifferentiableOn ℝ G (Ioi 0) :=
    (hF_diff.comp (differentiable_id.add (differentiable_const (-δ)))).differentiableOn
  have hjen := jensen_concaveOn_Ioi_of_differentiableOn hlam hy hG_conc hG_diff
  have hlhs : G (weightedArithMean lam y) = F (weightedArithMean lam x) := by
    change F (weightedArithMean lam y + -δ) = F (weightedArithMean lam x)
    rw [weightedArithMean_add_const hlam δ, add_neg_cancel_right]
  have hrhs : G ∘ y = F ∘ x := by
    funext i
    change F (x i + δ + -δ) = F (x i)
    rw [add_neg_cancel_right]
  rwa [hlhs, hrhs] at hjen

/-- Specialization of differentiable convex Jensen's inequality to strictly ordered positive nodes
`0 < x 0 < x 1 < ⋯ < x n` indexed by `Fin (n + 1)`. -/
theorem jensen_convexOn_fin {n : ℕ} {lam x : Fin (n + 1) → ℝ} {F : ℝ → ℝ}
    (hlam : ∀ i, 0 < lam i) (hx0 : 0 < x 0) (hx_mono : StrictMono x)
    (hF_conv : ConvexOn ℝ (Ioi 0) F) (hF_diff : DifferentiableOn ℝ F (Ioi 0)) :
    F (weightedArithMean lam x) ≤ weightedArithMean lam (F ∘ x) :=
  jensen_convexOn_Ioi_of_differentiableOn hlam (strictMono_pos_fin hx0 hx_mono) hF_conv hF_diff

/-- Specialization of differentiable concave Jensen's inequality to strictly ordered positive nodes
`0 < x 0 < x 1 < ⋯ < x n` indexed by `Fin (n + 1)`. -/
theorem jensen_concaveOn_fin {n : ℕ} {lam x : Fin (n + 1) → ℝ} {F : ℝ → ℝ}
    (hlam : ∀ i, 0 < lam i) (hx0 : 0 < x 0) (hx_mono : StrictMono x)
    (hF_conc : ConcaveOn ℝ (Ioi 0) F) (hF_diff : DifferentiableOn ℝ F (Ioi 0)) :
    weightedArithMean lam (F ∘ x) ≤ F (weightedArithMean lam x) :=
  jensen_concaveOn_Ioi_of_differentiableOn hlam (strictMono_pos_fin hx0 hx_mono) hF_conc hF_diff

/-! ### 3. Weighted AM-GM Inequality from Thermodynamic Entropy Production -/

private lemma sum_entropy_const_cap_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {c x : ι → ℝ} (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 < x i) :
    ∑ i, ∫ u in x i..weightedArithMean c x, c i / u =
      (∑ i, c i) * (Real.log (weightedArithMean c x) - Real.log (weightedGeomMean c x)) := by
  have hx₀ : 0 < weightedArithMean c x := weightedArithMean_pos hc hx
  have hint : ∀ i ∈ Finset.univ, ∫ u in x i..weightedArithMean c x, c i / u =
      c i * Real.log (weightedArithMean c x) - c i * Real.log (x i) := by
    intro i _
    rw [integral_div_eq_mul_log_sub (hx i) hx₀, mul_sub]
  rw [Finset.sum_congr rfl hint, Finset.sum_sub_distrib, ← Finset.sum_mul,
    mul_sub, log_weightedGeomMean hc hx, mul_div_cancel₀ _ (sum_weights_pos hc).ne']

/-- Weighted AM-GM inequality `weightedGeomMean c x ≤ weightedArithMean c x` for positive weights
`c i > 0` and positive reals `x i > 0`, derived from non-negativity of thermodynamic entropy
production (`thermodynamic_entropy_change_nonneg`) for constant capacities `f i u = c i`. -/
theorem weightedGeomMean_le_weightedArithMean {ι : Type*} [Fintype ι] [Nonempty ι]
    {c x : ι → ℝ} (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 < x i) :
    weightedGeomMean c x ≤ weightedArithMean c x := by
  have hent := thermodynamic_entropy_change_nonneg
    (continuousOn_const_cap c) (pos_const_cap hc) hx
  rw [equilibriumTemp_const_eq_weightedArithMean hc hx,
    sum_entropy_const_cap_eq hc hx] at hent
  have hlog : Real.log (weightedGeomMean c x) ≤ Real.log (weightedArithMean c x) := by
    have hnonneg := nonneg_of_mul_nonneg_right hent (sum_weights_pos hc)
    linarith
  exact (Real.log_le_log_iff (weightedGeomMean_pos hc hx) (weightedArithMean_pos hc hx)).mp hlog

/-- Strict weighted AM-GM inequality `weightedGeomMean c x < weightedArithMean c x` when at least
two positive entries `x i ≠ x j` are distinct, derived from strict positivity of thermodynamic
entropy production (`thermodynamic_entropy_change_pos`). -/
theorem weightedGeomMean_lt_weightedArithMean {ι : Type*} [Fintype ι] [Nonempty ι]
    {c x : ι → ℝ} (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 < x i) (hne : ∃ i j, x i ≠ x j) :
    weightedGeomMean c x < weightedArithMean c x := by
  have hent := thermodynamic_entropy_change_pos
    (continuousOn_const_cap c) (pos_const_cap hc) hx hne
  rw [equilibriumTemp_const_eq_weightedArithMean hc hx,
    sum_entropy_const_cap_eq hc hx] at hent
  have hlog : Real.log (weightedGeomMean c x) < Real.log (weightedArithMean c x) := by
    have hpos := pos_of_mul_pos_right hent (sum_weights_pos hc).le
    linarith
  exact (Real.log_lt_log_iff (weightedGeomMean_pos hc hx) (weightedArithMean_pos hc hx)).mp hlog

/-- Specialization of the weighted AM-GM inequality to strictly ordered positive reals
`0 < x 0 < x 1 < ⋯ < x n` indexed by `Fin (n + 1)`. -/
theorem weightedGeomMean_le_weightedArithMean_fin {n : ℕ} {c x : Fin (n + 1) → ℝ}
    (hc : ∀ i, 0 < c i) (hx0 : 0 < x 0) (hx_mono : StrictMono x) :
    weightedGeomMean c x ≤ weightedArithMean c x :=
  weightedGeomMean_le_weightedArithMean hc (strictMono_pos_fin hx0 hx_mono)

/-! ### 4. Weighted `p`-th Power Mean Inequalities -/

private lemma sum_integral_rpow_sub_one_eq {ι : Type*} [Fintype ι]
    {c x : ι → ℝ} {p x₀ : ℝ}
    (hx : ∀ i, 0 < x i) (hx₀ : 0 < x₀) (hp : p ≠ 0)
    (hint : ∀ i, IntervalIntegrable (fun u : ℝ ↦ u ^ (p - 1)) volume (x i) x₀) :
    ∑ i, ∫ u in x i..x₀, c i * u ^ (p - 1) =
      ((∑ i, c i) * x₀ ^ p - ∑ i, c i * x i ^ p) / p := by
  have hterm : ∀ i ∈ Finset.univ, ∫ u in x i..x₀, c i * u ^ (p - 1) =
      (c i * x₀ ^ p - c i * x i ^ p) / p := by
    intro i _
    rw [intervalIntegral.integral_const_mul]
    have hd : ∀ u ∈ uIcc (x i) x₀, HasDerivAt (fun t : ℝ ↦ t ^ p / p) (u ^ (p - 1)) u := by
      intro u hu
      have hu_ne : u ≠ 0 := (uIcc_pos (hx i) hx₀ u hu).ne'
      convert (Real.hasDerivAt_rpow_const (Or.inl hu_ne)).div_const p using 1
      exact (mul_div_cancel_left₀ _ hp).symm
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint i)]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]

/-- For `p ∈ (0, 1)`, `u ↦ u ^ (p - 1)` is decreasing on `(0, ∞)`, so the equilibrium integral sum
`∑ i, ∫ u in x i..weightedArithMean c x, c i * u ^ (p - 1)` is non-negative. -/
theorem sum_integral_rpow_sub_one_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {c x : ι → ℝ} {p : ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 < x i) (hp : p ∈ Ioo 0 1) :
    0 ≤ ∑ i, ∫ u in x i..weightedArithMean c x, c i * u ^ (p - 1) := by
  have hanti : AntitoneOn (fun u : ℝ ↦ u ^ (p - 1)) (Ioi 0) :=
    (Real.strictAntiOn_rpow_Ioi_of_exponent_neg (sub_neg.mpr hp.2)).antitoneOn
  have hineq := sum_integral_mul_nonneg_of_antitoneOn
    (continuousOn_const_cap c) (pos_const_cap hc) hx (convex_Ioi 0) hx hanti
  rwa [equilibriumTemp_const_eq_weightedArithMean hc hx] at hineq

/-- Weighted `p`-th power inequality for `p ∈ (0, 1)`:
`weightedArithMean c (fun i ↦ x i ^ p) ≤ weightedArithMean c x ^ p`. -/
theorem weightedArithMean_rpow_le_rpow_weightedArithMean {ι : Type*} [Fintype ι] [Nonempty ι]
    {c x : ι → ℝ} {p : ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 < x i) (hp : p ∈ Ioo 0 1) :
    weightedArithMean c (fun i ↦ x i ^ p) ≤ weightedArithMean c x ^ p := by
  let x₀ := weightedArithMean c x
  have hx₀ : 0 < x₀ := weightedArithMean_pos hc hx
  have hanti : AntitoneOn (fun u : ℝ ↦ u ^ (p - 1)) (Ioi 0) :=
    (Real.strictAntiOn_rpow_Ioi_of_exponent_neg (sub_neg.mpr hp.2)).antitoneOn
  have hint : ∀ i, IntervalIntegrable (fun u : ℝ ↦ u ^ (p - 1)) volume (x i) x₀ := fun i ↦
    (hanti.mono (uIcc_pos (hx i) hx₀)).intervalIntegrable
  have hineq := sum_integral_rpow_sub_one_nonneg hc hx hp
  rw [sum_integral_rpow_sub_one_eq hx hx₀ hp.1.ne' hint,
    div_nonneg_iff] at hineq
  have hnum : 0 ≤ (∑ i, c i) * x₀ ^ p - ∑ i, c i * x i ^ p := by
    rcases hineq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · linarith [hp.1]
  rw [weightedArithMean_def, div_le_iff₀ (sum_weights_pos hc)]
  linarith

/-- For `1 < p`, `u ↦ u ^ (p - 1)` is increasing on `(0, ∞)`, so the equilibrium integral sum
`∑ i, ∫ u in x i..weightedArithMean c x, c i * u ^ (p - 1)` is non-positive. -/
theorem sum_integral_rpow_sub_one_nonpos {ι : Type*} [Fintype ι] [Nonempty ι]
    {c x : ι → ℝ} {p : ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 < x i) (hp : 1 < p) :
    ∑ i, ∫ u in x i..weightedArithMean c x, c i * u ^ (p - 1) ≤ 0 := by
  have hmono : MonotoneOn (fun u : ℝ ↦ u ^ (p - 1)) (Ioi 0) :=
    ((Real.strictMonoOn_rpow_Ici_of_exponent_pos (sub_pos.mpr hp)).mono
      Ioi_subset_Ici_self).monotoneOn
  have hineq := sum_integral_mul_nonpos_of_monotoneOn
    (continuousOn_const_cap c) (pos_const_cap hc) hx (convex_Ioi 0) hx hmono
  rwa [equilibriumTemp_const_eq_weightedArithMean hc hx] at hineq

/-- Weighted `p`-th power inequality for `1 < p`:
`weightedArithMean c x ^ p ≤ weightedArithMean c (fun i ↦ x i ^ p)`. -/
theorem rpow_weightedArithMean_le_weightedArithMean_rpow {ι : Type*} [Fintype ι] [Nonempty ι]
    {c x : ι → ℝ} {p : ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 < x i) (hp : 1 < p) :
    weightedArithMean c x ^ p ≤ weightedArithMean c (fun i ↦ x i ^ p) := by
  let x₀ := weightedArithMean c x
  have hx₀ : 0 < x₀ := weightedArithMean_pos hc hx
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hmono : MonotoneOn (fun u : ℝ ↦ u ^ (p - 1)) (Ioi 0) :=
    ((Real.strictMonoOn_rpow_Ici_of_exponent_pos (sub_pos.mpr hp)).mono
      Ioi_subset_Ici_self).monotoneOn
  have hint : ∀ i, IntervalIntegrable (fun u : ℝ ↦ u ^ (p - 1)) volume (x i) x₀ := fun i ↦
    (hmono.mono (uIcc_pos (hx i) hx₀)).intervalIntegrable
  have hineq := sum_integral_rpow_sub_one_nonpos hc hx hp
  rw [sum_integral_rpow_sub_one_eq hx hx₀ hp_pos.ne' hint,
    div_nonpos_iff] at hineq
  have hnum : (∑ i, c i) * x₀ ^ p - ∑ i, c i * x i ^ p ≤ 0 := by
    rcases hineq with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · exact h1
  rw [weightedArithMean_def c (fun i ↦ x i ^ p), le_div_iff₀ (sum_weights_pos hc)]
  linarith

/-- Specialization of the `p ∈ (0, 1)` weighted `p`-th power inequality to strictly ordered
positive reals `0 < x 0 < x 1 < ⋯ < x n` indexed by `Fin (n + 1)`. -/
theorem weightedArithMean_rpow_le_rpow_weightedArithMean_fin {n : ℕ}
    {c x : Fin (n + 1) → ℝ} {p : ℝ}
    (hc : ∀ i, 0 < c i) (hx0 : 0 < x 0) (hx_mono : StrictMono x) (hp : p ∈ Ioo 0 1) :
    weightedArithMean c (fun i ↦ x i ^ p) ≤ weightedArithMean c x ^ p :=
  weightedArithMean_rpow_le_rpow_weightedArithMean hc (strictMono_pos_fin hx0 hx_mono) hp

/-- Specialization of the `1 < p` weighted `p`-th power inequality to strictly ordered positive
reals `0 < x 0 < x 1 < ⋯ < x n` indexed by `Fin (n + 1)`. -/
theorem rpow_weightedArithMean_le_weightedArithMean_rpow_fin {n : ℕ}
    {c x : Fin (n + 1) → ℝ} {p : ℝ}
    (hc : ∀ i, 0 < c i) (hx0 : 0 < x 0) (hx_mono : StrictMono x) (hp : 1 < p) :
    weightedArithMean c x ^ p ≤ weightedArithMean c (fun i ↦ x i ^ p) :=
  rpow_weightedArithMean_le_weightedArithMean_rpow hc (strictMono_pos_fin hx0 hx_mono) hp

/-! ### 5. Non-Jensen Weighted GM/AM Inequalities and Counterexamples -/

/-! #### 5A. Shifted Power-Product Geometric-Mean Inequality -/

private lemma mul_rpow_div_rpow_add_decomp {u c₀ k : ℝ} (hu : 0 < u) (hc₀ : 0 ≤ c₀) :
    k * u ^ k / (u ^ k + c₀) = k - k * c₀ / (u ^ k + c₀) := by
  have hden : (u ^ k + c₀) ≠ 0 := (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hu k) hc₀).ne'
  field_simp [hden]
  ring

/-- For any `c₀ ≥ 0` and any real exponent `k ∈ ℝ`, the function
`u ↦ k * u ^ k / (u ^ k + c₀)` is monotone increasing on `(0, ∞)`. -/
theorem monotoneOn_mul_rpow_div_rpow_add {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (k : ℝ) :
    MonotoneOn (fun u ↦ k * u ^ k / (u ^ k + c₀)) (Ioi 0) := by
  intro u₁ hu₁ u₂ hu₂ hle
  dsimp only
  rw [mul_rpow_div_rpow_add_decomp hu₁ hc₀, mul_rpow_div_rpow_add_decomp hu₂ hc₀]
  have hd₁ : 0 < u₁ ^ k + c₀ := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hu₁ k) hc₀
  have hd₂ : 0 < u₂ ^ k + c₀ := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hu₂ k) hc₀
  rcases le_or_gt 0 k with hk | hk
  · have hpow : u₁ ^ k ≤ u₂ ^ k := Real.rpow_le_rpow hu₁.le hle hk
    have hdiv : k * c₀ / (u₂ ^ k + c₀) ≤ k * c₀ / (u₁ ^ k + c₀) :=
      div_le_div_of_nonneg_left (mul_nonneg hk hc₀) hd₁ (by linarith)
    linarith
  · have hpow : u₂ ^ k ≤ u₁ ^ k := Real.rpow_le_rpow_of_nonpos hu₁ hle hk.le
    have hdiv : (-k * c₀) / (u₁ ^ k + c₀) ≤ (-k * c₀) / (u₂ ^ k + c₀) :=
      div_le_div_of_nonneg_left (mul_nonneg (neg_nonneg.mpr hk.le) hc₀) hd₂ (by linarith)
    have hrew₁ : k - k * c₀ / (u₁ ^ k + c₀) = k + (-k * c₀) / (u₁ ^ k + c₀) := by ring
    have hrew₂ : k - k * c₀ / (u₂ ^ k + c₀) = k + (-k * c₀) / (u₂ ^ k + c₀) := by ring
    linarith

/-- For `c₀ > 0` and `k ≠ 0`, the function `u ↦ k * u ^ k / (u ^ k + c₀)` is strictly increasing on
`(0, ∞)`. -/
theorem strictMonoOn_mul_rpow_div_rpow_add {c₀ k : ℝ} (hc₀ : 0 < c₀) (hk : k ≠ 0) :
    StrictMonoOn (fun u ↦ k * u ^ k / (u ^ k + c₀)) (Ioi 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  dsimp only
  rw [mul_rpow_div_rpow_add_decomp hu₁ hc₀.le, mul_rpow_div_rpow_add_decomp hu₂ hc₀.le]
  have hd₁ : 0 < u₁ ^ k + c₀ := add_pos (Real.rpow_pos_of_pos hu₁ k) hc₀
  have hd₂ : 0 < u₂ ^ k + c₀ := add_pos (Real.rpow_pos_of_pos hu₂ k) hc₀
  rcases hk.lt_or_gt with hk_neg | hk_pos
  · have hpow : u₂ ^ k < u₁ ^ k := Real.rpow_lt_rpow_of_neg hu₁ hlt hk_neg
    have hdiv : (-k * c₀) / (u₁ ^ k + c₀) < (-k * c₀) / (u₂ ^ k + c₀) :=
      div_lt_div_of_pos_left (mul_pos (neg_pos.mpr hk_neg) hc₀) hd₂ (by linarith)
    have hrew₁ : k - k * c₀ / (u₁ ^ k + c₀) = k + (-k * c₀) / (u₁ ^ k + c₀) := by ring
    have hrew₂ : k - k * c₀ / (u₂ ^ k + c₀) = k + (-k * c₀) / (u₂ ^ k + c₀) := by ring
    linarith
  · have hpow : u₁ ^ k < u₂ ^ k := Real.rpow_lt_rpow hu₁.le hlt hk_pos
    have hdiv : k * c₀ / (u₂ ^ k + c₀) < k * c₀ / (u₁ ^ k + c₀) :=
      div_lt_div_of_pos_left (mul_pos hk_pos hc₀) hd₁ (by linarith)
    linarith

private lemma integral_rpow_div_rpow_add_eq {a b c₀ k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc₀ : 0 ≤ c₀) :
    ∫ u in a..b, k * u ^ (k - 1) / (u ^ k + c₀) =
      Real.log (b ^ k + c₀) - Real.log (a ^ k + c₀) := by
  have hd : ∀ u ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ Real.log (t ^ k + c₀)) (k * u ^ (k - 1) / (u ^ k + c₀)) u := by
    intro u hu
    have hu_pos : 0 < u := uIcc_pos ha hb u hu
    have hden_pos : 0 < u ^ k + c₀ := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hu_pos k) hc₀
    have hinner : HasDerivAt (fun t : ℝ ↦ t ^ k + c₀) (k * u ^ (k - 1)) u :=
      (Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')).add_const c₀
    exact hinner.log hden_pos.ne'
  have hcont : ContinuousOn (fun u : ℝ ↦ k * u ^ (k - 1) / (u ^ k + c₀)) (uIcc a b) := by
    have hnum : ContinuousOn (fun u : ℝ ↦ k * u ^ (k - 1)) (uIcc a b) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun u hu ↦
        Or.inl (uIcc_pos ha hb u hu).ne')
    have hden : ContinuousOn (fun u : ℝ ↦ u ^ k + c₀) (uIcc a b) :=
      (continuousOn_id.rpow_const fun u hu ↦ Or.inl (uIcc_pos ha hb u hu).ne').add
        continuousOn_const
    exact hnum.div hden fun u hu ↦
      (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (uIcc_pos ha hb u hu) k) hc₀).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable

/-- Weighted geometric-mean monotone-weight integral inequality for `f i u = c i / u` and
`g u = k * u ^ k / (u ^ k + c₀)` (`c₀ ≥ 0`, `k ∈ ℝ`):
`∑ i, c i * ∫ u in x i..weightedGeomMean c x, k * u ^ (k - 1) / (u ^ k + c₀) ≤ 0`. -/
theorem sum_integral_gm_rpow_div_nonpos {ι : Type*} [Fintype ι] [Nonempty ι]
    {c x : ι → ℝ} {c₀ : ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 < x i) (hc₀ : 0 ≤ c₀) (k : ℝ) :
    ∑ i, c i * ∫ u in x i..weightedGeomMean c x, k * u ^ (k - 1) / (u ^ k + c₀) ≤ 0 := by
  have hineq := sum_integral_mul_nonpos_of_monotoneOn
    (continuousOn_div_cap c) (pos_div_cap hc) hx (convex_Ioi 0) hx
    (monotoneOn_mul_rpow_div_rpow_add hc₀ k)
  rw [equilibriumTemp_div_eq_weightedGeomMean hc hx] at hineq
  have hx₀ : 0 < weightedGeomMean c x := weightedGeomMean_pos hc hx
  have hcongr : (∑ i, ∫ u in x i..weightedGeomMean c x,
        (c i / u) * (k * u ^ k / (u ^ k + c₀))) =
      ∑ i, c i * ∫ u in x i..weightedGeomMean c x, k * u ^ (k - 1) / (u ^ k + c₀) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hu_pos : 0 < u := uIcc_pos (hx i) hx₀ u hu
    rw [Real.rpow_sub hu_pos k 1, Real.rpow_one]
    ring
  rwa [← hcongr]

/-- Shifted power-product inequality for the weighted geometric mean (`c₀ ≥ 0`, `k ∈ ℝ`):
`(weightedGeomMean c x ^ k + c₀) ^ (∑ i, c i) ≤ ∏ i, (x i ^ k + c₀) ^ c i`. -/
theorem rpow_weightedGeomMean_add_rpow_le_prod {ι : Type*} [Fintype ι] [Nonempty ι]
    {c x : ι → ℝ} {c₀ : ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 < x i) (hc₀ : 0 ≤ c₀) (k : ℝ) :
    (weightedGeomMean c x ^ k + c₀) ^ (∑ i, c i) ≤ ∏ i, (x i ^ k + c₀) ^ c i := by
  let x₀ := weightedGeomMean c x
  have hx₀ : 0 < x₀ := weightedGeomMean_pos hc hx
  have hineq := sum_integral_gm_rpow_div_nonpos hc hx hc₀ k
  have hrew : (∑ i, c i * ∫ u in x i..x₀, k * u ^ (k - 1) / (u ^ k + c₀)) =
      (∑ i, c i) * Real.log (x₀ ^ k + c₀) - ∑ i, c i * Real.log (x i ^ k + c₀) := by
    have hterm : ∀ i ∈ Finset.univ,
        c i * ∫ u in x i..x₀, k * u ^ (k - 1) / (u ^ k + c₀) =
          c i * Real.log (x₀ ^ k + c₀) - c i * Real.log (x i ^ k + c₀) := by
      intro i _
      rw [integral_rpow_div_rpow_add_eq (hx i) hx₀ hc₀, mul_sub]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hrew, sub_nonpos] at hineq
  have hlhs_pos : 0 < (x₀ ^ k + c₀) ^ (∑ i, c i) :=
    Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx₀ k) hc₀) _
  have hfac_pos : ∀ i, 0 < (x i ^ k + c₀) ^ c i := fun i ↦
    Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (hx i) k) hc₀) _
  have hrhs_pos : 0 < ∏ i, (x i ^ k + c₀) ^ c i := Finset.prod_pos fun i _ ↦ hfac_pos i
  rw [← Real.log_le_log_iff hlhs_pos hrhs_pos,
    Real.log_rpow (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx₀ k) hc₀),
    Real.log_prod fun i _ ↦ (hfac_pos i).ne']
  have hsum_logs : ∑ i, Real.log ((x i ^ k + c₀) ^ c i) = ∑ i, c i * Real.log (x i ^ k + c₀) :=
    Finset.sum_congr rfl fun i _ ↦
      Real.log_rpow (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (hx i) k) hc₀) (c i)
  rwa [hsum_logs]

/-- Counterexample showing that if the weight `c i` is duplicated both outside and inside the
integral in `∑ i, c i * ∫ u in x i..weightedGeomMean c x, c i * k * u ^ (k - 1) / (u ^ k + c₀)`,
the sum can be strictly positive even for strictly ordered positive entries `x = ![1, 16]` and
positive weights `c = ![3, 1]` (`k = 1`, `c₀ = 1`, `weightedGeomMean c x = 2`). -/
theorem duplicated_weight_gm_integral_counterexample :
    let c : Fin 2 → ℝ := ![3, 1]
    let x : Fin 2 → ℝ := ![1, 16]
    let k : ℝ := 1
    let c₀ : ℝ := 1
    0 < x 0 ∧ StrictMono x ∧ (∀ i, 0 < c i) ∧
    weightedGeomMean c x = 2 ∧
    0 < ∑ i : Fin 2,
      c i * ∫ u in x i..weightedGeomMean c x, c i * k * u ^ (k - 1) / (u ^ k + c₀) := by
  intro c x k c₀
  have hx0 : 0 < x 0 := by change (0 : ℝ) < 1; norm_num
  have hx_mono : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij; norm_num [x]
  have hc : ∀ i, 0 < c i := by
    intro i
    fin_cases i <;> norm_num [c]
  have hgm : weightedGeomMean c x = 2 := by
    rw [weightedGeomMean_def, Fin.prod_univ_two, Fin.sum_univ_two]
    simp only [c, x, Matrix.cons_val_zero, Matrix.cons_val_one, Real.one_rpow, one_mul,
      Real.rpow_one]
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [h16, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨hx0, hx_mono, hc, hgm, ?_⟩
  rw [hgm, Fin.sum_univ_two]
  simp only [c, x, k, c₀, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hint0 : ∫ u in (1 : ℝ)..2, (3 : ℝ) * 1 * u ^ ((1 : ℝ) - 1) / (u ^ (1 : ℝ) + 1) =
      3 * (Real.log 3 - Real.log 2) := by
    have hcongr : EqOn (fun u : ℝ ↦ (3 : ℝ) * 1 * u ^ ((1 : ℝ) - 1) / (u ^ (1 : ℝ) + 1))
        (fun u : ℝ ↦ 3 * ((1 : ℝ) * u ^ ((1 : ℝ) - 1) / (u ^ (1 : ℝ) + 1)))
        (uIcc (1 : ℝ) 2) := fun u _ ↦ by ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      integral_rpow_div_rpow_add_eq (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hint1 : ∫ u in (16 : ℝ)..2, (1 : ℝ) * 1 * u ^ ((1 : ℝ) - 1) / (u ^ (1 : ℝ) + 1) =
      Real.log 3 - Real.log 17 := by
    have hcongr : EqOn (fun u : ℝ ↦ (1 : ℝ) * 1 * u ^ ((1 : ℝ) - 1) / (u ^ (1 : ℝ) + 1))
        (fun u : ℝ ↦ (1 : ℝ) * u ^ ((1 : ℝ) - 1) / (u ^ (1 : ℝ) + 1))
        (uIcc (16 : ℝ) 2) := fun u _ ↦ by ring
    rw [intervalIntegral.integral_congr hcongr,
      integral_rpow_div_rpow_add_eq (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [hint0, hint1]
  have hlog32 : Real.log 3 - Real.log 2 = Real.log (3 / 2) :=
    (Real.log_div (by norm_num) (by norm_num)).symm
  have hlog317 : Real.log 3 - Real.log 17 = Real.log (3 / 17) :=
    (Real.log_div (by norm_num) (by norm_num)).symm
  have hcomb : 3 * (3 * (Real.log 3 - Real.log 2)) + 1 * (Real.log 3 - Real.log 17) =
      Real.log ((3 / 2 : ℝ) ^ 9 * (3 / 17)) := by
    rw [hlog32, hlog317, one_mul, ← mul_assoc]
    rw [show (3 : ℝ) * 3 = ((9 : ℕ) : ℝ) by norm_num,
      ← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  rw [hcomb]
  exact Real.log_pos (by norm_num)

/-! #### 5B. Logarithmic Ratio `log (GM) / GM` vs `AM (log x / x)` -/

private lemma integral_one_sub_log_div_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in a..b, (1 - Real.log u) / u ^ 2 = Real.log b / b - Real.log a / a := by
  have hd : ∀ u ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ Real.log t / t) ((1 - Real.log u) / u ^ 2) u := by
    intro u hu
    have hu_ne : u ≠ 0 := (uIcc_pos ha hb u hu).ne'
    convert (Real.hasDerivAt_log hu_ne).div (hasDerivAt_id' u) hu_ne using 1
    rw [inv_mul_cancel₀ hu_ne, mul_one]
  have hcont : ContinuousOn (fun u : ℝ ↦ (1 - Real.log u) / u ^ 2) (uIcc a b) := by
    have hlog : ContinuousOn Real.log (uIcc a b) :=
      Real.continuousOn_log.mono fun u hu ↦ (uIcc_pos ha hb u hu).ne'
    exact (continuousOn_const.sub hlog).div (continuousOn_pow 2) fun u hu ↦
      pow_ne_zero 2 (uIcc_pos ha hb u hu).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable

private lemma sum_mul_integral_one_sub_log_div_sq {ι : Type*} [Fintype ι]
    {c x : ι → ℝ} {x₀ : ℝ} (hx : ∀ i, 0 < x i) (hx₀ : 0 < x₀) :
    ∑ i, c i * ∫ u in x i..x₀, (1 - Real.log u) / u ^ 2 =
      (∑ i, c i) * (Real.log x₀ / x₀) - ∑ i, c i * (Real.log (x i) / x i) := by
  have hterm : ∀ i ∈ Finset.univ,
      c i * ∫ u in x i..x₀, (1 - Real.log u) / u ^ 2 =
        c i * (Real.log x₀ / x₀) - c i * (Real.log (x i) / x i) := by
    intro i _
    rw [integral_one_sub_log_div_sq (hx i) hx₀, mul_sub]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]

/-- At every `u > 0`, `t ↦ (1 - Real.log t) / t` has derivative `(Real.log u - 2) / u ^ 2`. -/
theorem hasDerivAt_one_sub_log_div {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t ↦ (1 - Real.log t) / t) ((Real.log u - 2) / u ^ 2) u := by
  have hnum : HasDerivAt (fun t ↦ 1 - Real.log t) (0 - u⁻¹) u :=
    (hasDerivAt_const u 1).sub (Real.hasDerivAt_log hu.ne')
  convert hnum.div (hasDerivAt_id' u) hu.ne' using 1
  have hne : u ≠ 0 := hu.ne'
  field_simp [hne]
  ring

/-- For `u ∈ (0, e²)`, the derivative of `t ↦ (1 - Real.log t) / t` at `u` is strictly negative. -/
theorem deriv_one_sub_log_div_neg_on_Ioo {u : ℝ} (hu : u ∈ Ioo 0 (Real.exp 2)) :
    deriv (fun t ↦ (1 - Real.log t) / t) u < 0 := by
  rw [(hasDerivAt_one_sub_log_div hu.1).deriv]
  have hlog : Real.log u < 2 := by
    simpa only [Real.log_exp] using Real.log_lt_log hu.1 hu.2
  exact div_neg_of_neg_of_pos (sub_neg.mpr hlog) (sq_pos_of_pos hu.1)

/-- For `u ∈ (e², ∞)`, the derivative of `t ↦ (1 - Real.log t) / t` at `u` is strictly positive. -/
theorem deriv_one_sub_log_div_pos_on_Ioi {u : ℝ} (hu : u ∈ Ioi (Real.exp 2)) :
    0 < deriv (fun t ↦ (1 - Real.log t) / t) u := by
  have hu_pos : 0 < u := (Real.exp_pos 2).trans hu
  rw [(hasDerivAt_one_sub_log_div hu_pos).deriv]
  have hlog : 2 < Real.log u := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hu
  exact div_pos (sub_pos.mpr hlog) (sq_pos_of_pos hu_pos)

/-- The function `u ↦ (1 - Real.log u) / u` is strictly decreasing on `(0, e²]`. -/
theorem strictAntiOn_one_sub_log_div_Ioc :
    StrictAntiOn (fun u ↦ (1 - Real.log u) / u) (Ioc 0 (Real.exp 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (Real.exp 2)) ?_ ?_
  · intro u hu
    exact (hasDerivAt_one_sub_log_div hu.1).continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    exact fun u hu ↦ deriv_one_sub_log_div_neg_on_Ioo hu

/-- The function `u ↦ (1 - Real.log u) / u` is strictly increasing on `[e², ∞)`. -/
theorem strictMonoOn_one_sub_log_div_Ici :
    StrictMonoOn (fun u ↦ (1 - Real.log u) / u) (Ici (Real.exp 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (Real.exp 2)) ?_ ?_
  · intro u hu
    exact (hasDerivAt_one_sub_log_div
      ((Real.exp_pos 2).trans_le hu)).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    exact fun u hu ↦ deriv_one_sub_log_div_pos_on_Ioi hu

private lemma sum_integral_one_sub_log_div_sq_gm_nonneg_Ioc {ι : Type*} [Fintype ι] [Nonempty ι]
    {c x : ι → ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, x i ∈ Ioc 0 (Real.exp 2)) :
    0 ≤ ∑ i, c i * ∫ u in x i..weightedGeomMean c x, (1 - Real.log u) / u ^ 2 := by
  have hx_pos : ∀ i, 0 < x i := fun i ↦ (hx i).1
  have hineq := sum_integral_mul_nonneg_of_antitoneOn
    (continuousOn_div_cap c) (pos_div_cap hc) hx_pos
    (convex_Ioc 0 (Real.exp 2)) hx strictAntiOn_one_sub_log_div_Ioc.antitoneOn
  rw [equilibriumTemp_div_eq_weightedGeomMean hc hx_pos] at hineq
  have hcongr : (∑ i, ∫ u in x i..weightedGeomMean c x,
        (c i / u) * ((1 - Real.log u) / u)) =
      ∑ i, c i * ∫ u in x i..weightedGeomMean c x, (1 - Real.log u) / u ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  rwa [← hcongr]

/-- Intermediate integral inequality on `(0, e²)` for `f i u = c i / u` and
`g u = (1 - Real.log u) / u`:
`0 ≤ ∑ i, c i * ∫ u in x i..weightedGeomMean c x, (1 - Real.log u) / u ^ 2`. -/
theorem sum_integral_one_sub_log_div_sq_gm_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {c x : ι → ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, x i ∈ Ioo 0 (Real.exp 2)) :
    0 ≤ ∑ i, c i * ∫ u in x i..weightedGeomMean c x, (1 - Real.log u) / u ^ 2 :=
  sum_integral_one_sub_log_div_sq_gm_nonneg_Ioc hc fun i ↦ Ioo_subset_Ioc_self (hx i)

/-- Sharp lower-interval logarithmic geometric-mean inequality on `(0, e²]`: the weighted
arithmetic mean of `Real.log (x i) / x i` is at most
`Real.log (weightedGeomMean c x) / weightedGeomMean c x`. -/
theorem weightedArithMean_log_div_le_log_weightedGeomMean_div_of_mem_Ioc
    {ι : Type*} [Fintype ι] [Nonempty ι] {c x : ι → ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, x i ∈ Ioc 0 (Real.exp 2)) :
    weightedArithMean c (fun i ↦ Real.log (x i) / x i) ≤
      Real.log (weightedGeomMean c x) / weightedGeomMean c x := by
  have hx_pos : ∀ i, 0 < x i := fun i ↦ (hx i).1
  have hx₀_pos : 0 < weightedGeomMean c x := weightedGeomMean_pos hc hx_pos
  have hineq := sum_integral_one_sub_log_div_sq_gm_nonneg_Ioc hc hx
  rw [sum_mul_integral_one_sub_log_div_sq hx_pos hx₀_pos, sub_nonneg] at hineq
  rw [weightedArithMean_def, div_le_iff₀ (sum_weights_pos hc)]
  linarith

/-- Lower-interval logarithmic geometric-mean inequality on `(0, e²)`: the weighted arithmetic
mean of `Real.log (x i) / x i` is at most
`Real.log (weightedGeomMean c x) / weightedGeomMean c x`. -/
theorem weightedArithMean_log_div_le_log_weightedGeomMean_div
    {ι : Type*} [Fintype ι] [Nonempty ι] {c x : ι → ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, x i ∈ Ioo 0 (Real.exp 2)) :
    weightedArithMean c (fun i ↦ Real.log (x i) / x i) ≤
      Real.log (weightedGeomMean c x) / weightedGeomMean c x :=
  weightedArithMean_log_div_le_log_weightedGeomMean_div_of_mem_Ioc hc
    fun i ↦ Ioo_subset_Ioc_self (hx i)

/-- Sharp upper-interval logarithmic geometric-mean inequality on `[e², ∞)`:
`Real.log (weightedGeomMean c x) / weightedGeomMean c x` is at most the weighted arithmetic mean
of `Real.log (x i) / x i`. -/
theorem log_weightedGeomMean_div_le_weightedArithMean_log_div_of_mem_Ici
    {ι : Type*} [Fintype ι] [Nonempty ι] {c x : ι → ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, x i ∈ Ici (Real.exp 2)) :
    Real.log (weightedGeomMean c x) / weightedGeomMean c x ≤
      weightedArithMean c (fun i ↦ Real.log (x i) / x i) := by
  have hx_pos : ∀ i, 0 < x i := fun i ↦ (Real.exp_pos 2).trans_le (hx i)
  have hx₀_pos : 0 < weightedGeomMean c x := weightedGeomMean_pos hc hx_pos
  have hineq := sum_integral_mul_nonpos_of_monotoneOn
    (continuousOn_div_cap c) (pos_div_cap hc) hx_pos
    (convex_Ici (Real.exp 2)) hx strictMonoOn_one_sub_log_div_Ici.monotoneOn
  rw [equilibriumTemp_div_eq_weightedGeomMean hc hx_pos] at hineq
  have hcongr : (∑ i, ∫ u in x i..weightedGeomMean c x,
        (c i / u) * ((1 - Real.log u) / u)) =
      ∑ i, c i * ∫ u in x i..weightedGeomMean c x, (1 - Real.log u) / u ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [hcongr, sum_mul_integral_one_sub_log_div_sq hx_pos hx₀_pos, sub_nonpos] at hineq
  rw [weightedArithMean_def, le_div_iff₀ (sum_weights_pos hc)]
  linarith

/-- Upper-interval logarithmic geometric-mean inequality on `(e², ∞)`:
`Real.log (weightedGeomMean c x) / weightedGeomMean c x` is at most the weighted arithmetic mean
of `Real.log (x i) / x i`. -/
theorem log_weightedGeomMean_div_le_weightedArithMean_log_div
    {ι : Type*} [Fintype ι] [Nonempty ι] {c x : ι → ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, x i ∈ Ioi (Real.exp 2)) :
    Real.log (weightedGeomMean c x) / weightedGeomMean c x ≤
      weightedArithMean c (fun i ↦ Real.log (x i) / x i) :=
  log_weightedGeomMean_div_le_weightedArithMean_log_div_of_mem_Ici hc
    fun i ↦ Ioi_subset_Ici_self (hx i)

/-! #### 5C. Logarithmic Ratio `log (AM) / AM` vs `AM (log x / x)` and Threshold Analysis -/

/-- At every `u > 0`, `t ↦ (1 - Real.log t) / t ^ 2` has derivative
`(2 * Real.log u - 3) / u ^ 3`. -/
theorem hasDerivAt_one_sub_log_div_sq {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t ↦ (1 - Real.log t) / t ^ 2) ((2 * Real.log u - 3) / u ^ 3) u := by
  have hnum : HasDerivAt (fun t ↦ 1 - Real.log t) (0 - u⁻¹) u :=
    (hasDerivAt_const u 1).sub (Real.hasDerivAt_log hu.ne')
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2) ((2 : ℕ) * u ^ (2 - 1)) u := hasDerivAt_pow 2 u
  convert hnum.div hden (pow_ne_zero 2 hu.ne') using 1
  have hne : u ≠ 0 := hu.ne'
  field_simp [hne]
  ring

/-- For `u ∈ (0, e ^ (3 / 2))`, the derivative of `t ↦ (1 - Real.log t) / t ^ 2` at `u` is
strictly negative. -/
theorem deriv_one_sub_log_div_sq_neg_on_Ioo {u : ℝ} (hu : u ∈ Ioo 0 (Real.exp (3 / 2))) :
    deriv (fun t ↦ (1 - Real.log t) / t ^ 2) u < 0 := by
  rw [(hasDerivAt_one_sub_log_div_sq hu.1).deriv]
  have hlog : Real.log u < 3 / 2 := by
    simpa only [Real.log_exp] using Real.log_lt_log hu.1 hu.2
  exact div_neg_of_neg_of_pos (by linarith) (pow_pos hu.1 3)

/-- For `u ∈ (e ^ (3 / 2), ∞)`, the derivative of `t ↦ (1 - Real.log t) / t ^ 2` at `u` is
strictly positive. -/
theorem deriv_one_sub_log_div_sq_pos_on_Ioi {u : ℝ} (hu : u ∈ Ioi (Real.exp (3 / 2))) :
    0 < deriv (fun t ↦ (1 - Real.log t) / t ^ 2) u := by
  have hu_pos : 0 < u := (Real.exp_pos (3 / 2)).trans hu
  rw [(hasDerivAt_one_sub_log_div_sq hu_pos).deriv]
  have hlog : 3 / 2 < Real.log u := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos (3 / 2)) hu
  exact div_pos (by linarith) (pow_pos hu_pos 3)

/-- The function `u ↦ (1 - Real.log u) / u ^ 2` is strictly decreasing on `(0, e ^ (3 / 2)]`. -/
theorem strictAntiOn_one_sub_log_div_sq_Ioc :
    StrictAntiOn (fun u ↦ (1 - Real.log u) / u ^ 2) (Ioc 0 (Real.exp (3 / 2))) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (Real.exp (3 / 2))) ?_ ?_
  · intro u hu
    exact (hasDerivAt_one_sub_log_div_sq hu.1).continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    exact fun u hu ↦ deriv_one_sub_log_div_sq_neg_on_Ioo hu

/-- The function `u ↦ (1 - Real.log u) / u ^ 2` is strictly increasing on `[e ^ (3 / 2), ∞)`. -/
theorem strictMonoOn_one_sub_log_div_sq_Ici :
    StrictMonoOn (fun u ↦ (1 - Real.log u) / u ^ 2) (Ici (Real.exp (3 / 2))) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (Real.exp (3 / 2))) ?_ ?_
  · intro u hu
    exact (hasDerivAt_one_sub_log_div_sq
      ((Real.exp_pos (3 / 2)).trans_le hu)).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    exact fun u hu ↦ deriv_one_sub_log_div_sq_pos_on_Ioi hu

/-- Sharp lower-interval logarithmic arithmetic-mean inequality on `(0, e ^ (3 / 2)]`: the
weighted arithmetic mean of `Real.log (x i) / x i` is at most
`Real.log (weightedArithMean c x) / weightedArithMean c x`. -/
theorem weightedArithMean_log_div_le_log_weightedArithMean_div_of_mem_Ioc
    {ι : Type*} [Fintype ι] [Nonempty ι] {c x : ι → ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, x i ∈ Ioc 0 (Real.exp (3 / 2))) :
    weightedArithMean c (fun i ↦ Real.log (x i) / x i) ≤
      Real.log (weightedArithMean c x) / weightedArithMean c x := by
  have hx_pos : ∀ i, 0 < x i := fun i ↦ (hx i).1
  have hx₀_pos : 0 < weightedArithMean c x := weightedArithMean_pos hc hx_pos
  have hineq := sum_integral_mul_nonneg_of_antitoneOn
    (continuousOn_const_cap c) (pos_const_cap hc) hx_pos
    (convex_Ioc 0 (Real.exp (3 / 2))) hx strictAntiOn_one_sub_log_div_sq_Ioc.antitoneOn
  rw [equilibriumTemp_const_eq_weightedArithMean hc hx_pos] at hineq
  have hpull : (∑ i, ∫ u in x i..weightedArithMean c x, c i * ((1 - Real.log u) / u ^ 2)) =
      ∑ i, c i * ∫ u in x i..weightedArithMean c x, (1 - Real.log u) / u ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hpull, sum_mul_integral_one_sub_log_div_sq hx_pos hx₀_pos, sub_nonneg] at hineq
  rw [weightedArithMean_def c (fun i ↦ Real.log (x i) / x i), div_le_iff₀ (sum_weights_pos hc)]
  linarith

/-- Sharp lower-interval logarithmic arithmetic-mean inequality on `(0, e ^ (3 / 2))`: the
weighted arithmetic mean of `Real.log (x i) / x i` is at most
`Real.log (weightedArithMean c x) / weightedArithMean c x`. -/
theorem weightedArithMean_log_div_le_log_weightedArithMean_div
    {ι : Type*} [Fintype ι] [Nonempty ι] {c x : ι → ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, x i ∈ Ioo 0 (Real.exp (3 / 2))) :
    weightedArithMean c (fun i ↦ Real.log (x i) / x i) ≤
      Real.log (weightedArithMean c x) / weightedArithMean c x :=
  weightedArithMean_log_div_le_log_weightedArithMean_div_of_mem_Ioc hc
    fun i ↦ Ioo_subset_Ioc_self (hx i)

/-- Counterexample showing that `weightedArithMean c (fun i ↦ Real.log (x i) / x i) ≤
Real.log (weightedArithMean c x) / weightedArithMean c x` does not extend from `(0, e ^ (3 / 2))`
to `(0, e²)`: for `c = ![1, 1]` and `x = ![5, 6]`, every entry lies in `(0, e²)` (and in fact in
`(e ^ (3 / 2), e²)`), yet the strict reverse inequality holds. -/
theorem am_log_div_ge_counterexample_on_Ioo_exp_two :
    let c : Fin 2 → ℝ := ![1, 1]
    let x : Fin 2 → ℝ := ![5, 6]
    0 < x 0 ∧ StrictMono x ∧
    (∀ i, x i ∈ Ioo 0 (Real.exp 2)) ∧
    (∀ i, 0 < c i) ∧
    Real.log (weightedArithMean c x) / weightedArithMean c x <
      weightedArithMean c (fun i ↦ Real.log (x i) / x i) := by
  intro c x
  have hexp32_lt_5 : Real.exp (3 / 2) < 5 := by
    have hsq : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    have he1_lt := Real.exp_one_lt_d9
    have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hsq_lt : Real.exp (3 / 2) ^ 2 < 25 := by
      rw [hsq]
      nlinarith [sq_nonneg (Real.exp 1)]
    nlinarith [Real.exp_pos (3 / 2)]
  have h6_lt_exp2 : 6 < Real.exp 2 := by
    have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have he1_gt := Real.exp_one_gt_d9
    rw [he2]
    nlinarith
  have hx0 : 0 < x 0 := by change (0 : ℝ) < 5; norm_num
  have hx_mono : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij; norm_num [x]
  have hx_Ioo : ∀ i, x i ∈ Ioo 0 (Real.exp 2) := by
    intro i
    fin_cases i <;> exact ⟨by norm_num [x], by norm_num [x]; linarith⟩
  have hc : ∀ i, 0 < c i := by
    intro i
    fin_cases i <;> norm_num [c]
  have hx_Ici : ∀ i, x i ∈ Ici (Real.exp (3 / 2)) := by
    intro i
    fin_cases i <;> (change Real.exp (3 / 2) ≤ _; norm_num [x]; linarith)
  have hx_pos : ∀ i, 0 < x i := strictMono_pos_fin hx0 hx_mono
  have hx₀_pos : 0 < weightedArithMean c x := weightedArithMean_pos hc hx_pos
  have hstrict := sum_integral_mul_neg_of_strictMonoOn
    (continuousOn_const_cap c) (pos_const_cap hc) hx_pos
    (convex_Ici (Real.exp (3 / 2))) hx_Ici strictMonoOn_one_sub_log_div_sq_Ici
    ⟨0, 1, by norm_num [x]⟩
  rw [equilibriumTemp_const_eq_weightedArithMean hc hx_pos] at hstrict
  have hpull : (∑ i, ∫ u in x i..weightedArithMean c x, c i * ((1 - Real.log u) / u ^ 2)) =
      ∑ i, c i * ∫ u in x i..weightedArithMean c x, (1 - Real.log u) / u ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hpull, sum_mul_integral_one_sub_log_div_sq hx_pos hx₀_pos, sub_neg] at hstrict
  refine ⟨hx0, hx_mono, hx_Ioo, hc, ?_⟩
  rw [weightedArithMean_def c (fun i ↦ Real.log (x i) / x i), lt_div_iff₀ (sum_weights_pos hc)]
  linarith

/-- Sharp upper-interval logarithmic arithmetic-mean inequality on `[e ^ (3 / 2), ∞)`:
`Real.log (weightedArithMean c x) / weightedArithMean c x` is at most the weighted arithmetic mean
of `Real.log (x i) / x i`. -/
theorem log_weightedArithMean_div_le_weightedArithMean_log_div_of_mem_Ici
    {ι : Type*} [Fintype ι] [Nonempty ι] {c x : ι → ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, x i ∈ Ici (Real.exp (3 / 2))) :
    Real.log (weightedArithMean c x) / weightedArithMean c x ≤
      weightedArithMean c (fun i ↦ Real.log (x i) / x i) := by
  have hx_pos : ∀ i, 0 < x i := fun i ↦ (Real.exp_pos (3 / 2)).trans_le (hx i)
  have hx₀_pos : 0 < weightedArithMean c x := weightedArithMean_pos hc hx_pos
  have hineq := sum_integral_mul_nonpos_of_monotoneOn
    (continuousOn_const_cap c) (pos_const_cap hc) hx_pos
    (convex_Ici (Real.exp (3 / 2))) hx strictMonoOn_one_sub_log_div_sq_Ici.monotoneOn
  rw [equilibriumTemp_const_eq_weightedArithMean hc hx_pos] at hineq
  have hpull : (∑ i, ∫ u in x i..weightedArithMean c x, c i * ((1 - Real.log u) / u ^ 2)) =
      ∑ i, c i * ∫ u in x i..weightedArithMean c x, (1 - Real.log u) / u ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hpull, sum_mul_integral_one_sub_log_div_sq hx_pos hx₀_pos, sub_nonpos] at hineq
  rw [weightedArithMean_def c (fun i ↦ Real.log (x i) / x i), le_div_iff₀ (sum_weights_pos hc)]
  linarith

/-- Sharp open upper-interval logarithmic arithmetic-mean inequality on `(e ^ (3 / 2), ∞)`:
`Real.log (weightedArithMean c x) / weightedArithMean c x` is at most the weighted arithmetic mean
of `Real.log (x i) / x i`. -/
theorem log_weightedArithMean_div_le_weightedArithMean_log_div_of_exp_three_halves
    {ι : Type*} [Fintype ι] [Nonempty ι] {c x : ι → ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, x i ∈ Ioi (Real.exp (3 / 2))) :
    Real.log (weightedArithMean c x) / weightedArithMean c x ≤
      weightedArithMean c (fun i ↦ Real.log (x i) / x i) :=
  log_weightedArithMean_div_le_weightedArithMean_log_div_of_mem_Ici hc
    fun i ↦ Ioi_subset_Ici_self (hx i)

/-- Upper-interval logarithmic arithmetic-mean inequality on `(e², ∞)` (valid since
`e ^ (3 / 2) < e²`): `Real.log (weightedArithMean c x) / weightedArithMean c x` is at most the
weighted arithmetic mean of `Real.log (x i) / x i`. -/
theorem log_weightedArithMean_div_le_weightedArithMean_log_div
    {ι : Type*} [Fintype ι] [Nonempty ι] {c x : ι → ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, x i ∈ Ioi (Real.exp 2)) :
    Real.log (weightedArithMean c x) / weightedArithMean c x ≤
      weightedArithMean c (fun i ↦ Real.log (x i) / x i) := by
  refine log_weightedArithMean_div_le_weightedArithMean_log_div_of_exp_three_halves hc fun i ↦ ?_
  exact (Real.exp_lt_exp.mpr (by norm_num : (3 / 2 : ℝ) < 2)).trans (hx i)

end Papers.arxiv_2507_12206
