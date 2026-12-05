module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Homogeneous Linear
   Calculus of Order 1 and a $\lambda$-Taylor Formula", arXiv:2506.22976 (v1),
   https://arxiv.org/abs/2506.22976. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.EulerQExponential
public import Papers.arxiv_2506_22976.Calculus
import Mathlib.Topology.Order.Bornology

/-!
# Proportional Functional Equations and Iterated $\lambda$-Calculus on $q$-Pochhammer Products

Formalization in Lean under standard Lean axioms of Section 4 of Ronald Orozco López,
*"Homogeneous Linear Calculus of Order 1 and a $\lambda$-Taylor Formula"* (`arXiv:2506.22976v1`):

1. **$\mathbf{D}_\lambda$ reformulations of the first-order proportional equations**:
   equivalences `proportional_eq_first_iff_lambdaDeriv` and
   `proportional_eq_second_iff_lambdaDeriv` rewriting
   $x f(\lambda x) = x f(x) + a f(\lambda x)$ and $a f(x) = x f(x) - x f(\lambda x)$ in terms of
   $\mathbf{D}_\lambda f(x)$ for $x \ne 0$.
2. **First proportional equation $x f(\lambda x) = x f(x) + a f(\lambda x)$**:
   identification `qExpSecond_inv_eq_qPochhammerInf` between
   $\mathrm{E}_{1/\lambda}(-a/x)$ and $(a/x; \lambda^{-1})_\infty$, solution verification
   `qPochhammerInf_inv_satisfies_proportional_eq_first` and
   `qExpSecond_inv_satisfies_proportional_eq_first`, asymptotic boundary values
   `tendsto_qPochhammerInf_inv_cobounded` and `tendsto_qPochhammerInf_inv_atTop`, and uniqueness
   `unique_sol_proportional_eq_first` and `unique_sol_proportional_eq_first_real`.
3. **Second proportional equation $a f(x) = x f(x) - x f(\lambda x)$**:
   identification `qExpFirst_inv_eq_inv_qPochhammerInf` between
   $\mathrm{e}_{1/\lambda}(a/x)$ and $(a/x; \lambda^{-1})_\infty^{-1}$ on
   $\lVert a \rVert < \lVert x \rVert$, solution verification
   `inv_qPochhammerInf_satisfies_proportional_eq_second` and
   `qExpFirst_inv_satisfies_proportional_eq_second`, asymptotic boundary values
   `tendsto_inv_qPochhammerInf_cobounded` and `tendsto_inv_qPochhammerInf_atTop`, uniqueness
   `unique_sol_proportional_eq_second` and `unique_sol_proportional_eq_second_real` on
   $\lVert a \rVert < \lVert x \rVert$ (and $\lvert a \rvert < x$ on $\mathbb{R}$), and the
   global punctured-domain obstruction `not_exists_punctured_sol_proportional_eq_second` when
   $a \ne 0$.
4. **Iterated $\lambda$-derivatives and $\lambda$-integrals of $(ax; \lambda)_\infty^{\pm 1}$**:
   closed-form evaluation of $\mathbf{D}_\lambda^n (ax; \lambda)_\infty$ and
   $\mathbf{D}_\lambda^n (ax; \lambda)_\infty^{-1}$ (`iterate_lambdaDeriv_qPochhammerInf`,
   `iterate_lambdaDeriv_qPochhammerInf_of_norm_lt_one`,
   `iterate_lambdaDeriv_inv_qPochhammerInf`,
   `iterate_lambdaDeriv_inv_qPochhammerInf_of_norm_lt_one`) and of
   $\widehat{\mathrm{I}}_\lambda^n (ax; \lambda)_\infty$ and
   $\widehat{\mathrm{I}}_\lambda^n (ax; \lambda)_\infty^{-1}$
   (`iterate_lambdaIntegral_qPochhammerInf`, `iterate_lambdaIntegral_inv_qPochhammerInf`).

## Main declarations

* `Papers.arxiv_2506_22976.proportional_eq_first_iff_lambdaDeriv`,
  `Papers.arxiv_2506_22976.proportional_eq_second_iff_lambdaDeriv`.
* `Papers.arxiv_2506_22976.qExpSecond_inv_eq_qPochhammerInf`,
  `Papers.arxiv_2506_22976.qPochhammerInf_inv_satisfies_proportional_eq_first`,
  `Papers.arxiv_2506_22976.qExpSecond_inv_satisfies_proportional_eq_first`,
  `Papers.arxiv_2506_22976.continuousAt_qPochhammerInf_zero`,
  `Papers.arxiv_2506_22976.tendsto_qPochhammerInf_inv_cobounded`,
  `Papers.arxiv_2506_22976.tendsto_qPochhammerInf_inv_atTop`,
  `Papers.arxiv_2506_22976.unique_sol_proportional_eq_first`,
  `Papers.arxiv_2506_22976.unique_sol_proportional_eq_first_real`.
* `Papers.arxiv_2506_22976.qExpFirst_inv_eq_inv_qPochhammerInf`,
  `Papers.arxiv_2506_22976.inv_qPochhammerInf_satisfies_proportional_eq_second`,
  `Papers.arxiv_2506_22976.qExpFirst_inv_satisfies_proportional_eq_second`,
  `Papers.arxiv_2506_22976.tendsto_inv_qPochhammerInf_cobounded`,
  `Papers.arxiv_2506_22976.tendsto_inv_qPochhammerInf_atTop`,
  `Papers.arxiv_2506_22976.unique_sol_proportional_eq_second`,
  `Papers.arxiv_2506_22976.unique_sol_proportional_eq_second_real`,
  `Papers.arxiv_2506_22976.not_exists_punctured_sol_proportional_eq_second`,
  `Papers.arxiv_2506_22976.not_exists_punctured_sol_proportional_eq_second_real`.
* `Papers.arxiv_2506_22976.iterate_lambdaDeriv_qPochhammerInf`,
  `Papers.arxiv_2506_22976.iterate_lambdaDeriv_qPochhammerInf_of_norm_lt_one`,
  `Papers.arxiv_2506_22976.iterate_lambdaDeriv_inv_qPochhammerInf`,
  `Papers.arxiv_2506_22976.iterate_lambdaDeriv_inv_qPochhammerInf_of_norm_lt_one`.
* `Papers.arxiv_2506_22976.iterate_lambdaIntegral_qPochhammerInf`,
  `Papers.arxiv_2506_22976.iterate_lambdaIntegral_inv_qPochhammerInf`.
* `Papers.arxiv_2506_22976.proportionalEq_benchmark_witness_real`,
  `Papers.arxiv_2506_22976.proportionalEq_benchmark_witness_complex`,
  `Papers.arxiv_2506_22976.qPochhammerInf_iterate_witness_real`,
  `Papers.arxiv_2506_22976.qPochhammerInf_iterate_witness_complex`.

## Source correspondence

* `main.tex` (Section 4):
  - Equations at lines 365–368: `proportional_eq_first_iff_lambdaDeriv`,
    `proportional_eq_second_iff_lambdaDeriv`.
  - `\label{eqn_func1}` (Theorem 2, lines 327–352): `qExpSecond_inv_eq_qPochhammerInf`,
    `qPochhammerInf_inv_satisfies_proportional_eq_first`,
    `qExpSecond_inv_satisfies_proportional_eq_first`, `continuousAt_qPochhammerInf_zero`,
    `tendsto_qPochhammerInf_inv_cobounded`, `tendsto_qPochhammerInf_inv_atTop`,
    `unique_sol_proportional_eq_first`, `unique_sol_proportional_eq_first_real`.
  - `\label{eqn_func2}` (Theorem 3, lines 354–363): `qExpFirst_inv_eq_inv_qPochhammerInf`,
    `inv_qPochhammerInf_satisfies_proportional_eq_second`,
    `qExpFirst_inv_satisfies_proportional_eq_second`, `tendsto_inv_qPochhammerInf_cobounded`,
    `tendsto_inv_qPochhammerInf_atTop`, `unique_sol_proportional_eq_second`,
    `unique_sol_proportional_eq_second_real`, `not_exists_punctured_sol_proportional_eq_second`,
    `not_exists_punctured_sol_proportional_eq_second_real`.
  - Proposition 9 (lines 371–377): `iterate_lambdaDeriv_qPochhammerInf`,
    `iterate_lambdaDeriv_qPochhammerInf_of_norm_lt_one`,
    `iterate_lambdaDeriv_inv_qPochhammerInf`,
    `iterate_lambdaDeriv_inv_qPochhammerInf_of_norm_lt_one`.
  - Proposition 10 (lines 379–385): `iterate_lambdaIntegral_qPochhammerInf`,
    `iterate_lambdaIntegral_inv_qPochhammerInf`.

## Formalization Notes

* In Section 4, Theorem 3, the solution
  $f(x) = (a/x; \lambda^{-1})_\infty^{-1} = \mathrm{e}_{1/\lambda}(a/x)$ has poles at
  $x = a / \lambda^k$ ($k \in \mathbb{N}$) and series convergence disk
  $\lvert x \rvert > \lvert a \rvert$. Moreover, if $a \ne 0$, no total function on
  $\mathbb{k} \setminus \{0\}$ with $f(\infty) = 1$ can satisfy
  $a f(x) = x f(x) - x f(\lambda x)$ at $x = a$, since evaluating at $x = a$ forces
  $f(\lambda^n a) = 0$ for all $n \ge 1$, contradicting $f(\infty) = 1$
  (`not_exists_punctured_sol_proportional_eq_second`). Restricting the functional equation to
  $\lVert a \rVert < \lVert x \rVert$ (or $\lvert a \rvert < x$ on $\mathbb{R}$) makes the
  hypotheses satisfied by $(a/x; \lambda^{-1})_\infty^{-1} = \mathrm{e}_{1/\lambda}(a/x)$ and
  yields uniqueness (`unique_sol_proportional_eq_second`,
  `unique_sol_proportional_eq_second_real`).
-/

@[expose] public section

namespace Papers.arxiv_2506_22976

/-! ### $\mathbf{D}_\lambda$ Reformulations of Proportional Equations -/

section Reformulations

/-- Reformulation of the first proportional equation in terms of $\mathbf{D}_\lambda$: for
$x \ne 0$, $x f(\lambda x) = x f(x) + a f(\lambda x)$ if and only if
$a \mathbf{D}_\lambda f(x) = f(\lambda x) - f(x)$. -/
theorem proportional_eq_first_iff_lambdaDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (lam a : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    x * f (lam * x) = x * f x + a * f (lam * x) ↔
      a * lambdaDeriv lam f x = f (lam * x) - f x := by
  rw [lambdaDeriv_of_ne_zero lam f hx]
  constructor
  · intro h
    calc
      a * (f (lam * x) / x) = (a * f (lam * x)) / x := by ring
      _ = (x * f (lam * x) - x * f x) / x := by rw [eq_sub_of_add_eq' h.symm]
      _ = f (lam * x) - f x := by
        rw [← mul_sub, mul_div_cancel_left₀ _ hx]
  · intro h
    have hmul : a * f (lam * x) = x * (f (lam * x) - f x) := by
      calc
        a * f (lam * x) = x * (a * (f (lam * x) / x)) := by field_simp
        _ = x * (f (lam * x) - f x) := by rw [h]
    linear_combination -hmul

/-- Reformulation of the second proportional equation in terms of $\mathbf{D}_\lambda$: for
$x \ne 0$, $a f(x) = x f(x) - x f(\lambda x)$ if and only if
$\mathbf{D}_\lambda f(x) = x^{-1} (1 - a / x) f(x)$. -/
theorem proportional_eq_second_iff_lambdaDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (lam a : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    a * f x = x * f x - x * f (lam * x) ↔
      lambdaDeriv lam f x = x⁻¹ * (1 - a / x) * f x := by
  rw [lambdaDeriv_of_ne_zero lam f hx]
  constructor
  · intro h
    have h1 : f (lam * x) = (1 - a / x) * f x := by
      apply mul_left_cancel₀ hx
      calc
        x * f (lam * x) = x * f x - a * f x := by linear_combination h
        _ = x * ((1 - a / x) * f x) := by field_simp
    rw [h1]
    ring
  · intro h
    have h1 : x * f (lam * x) = x * f x - a * f x := by
      calc
        x * f (lam * x) = x ^ 2 * (f (lam * x) / x) := by field_simp
        _ = x ^ 2 * (x⁻¹ * (1 - a / x) * f x) := by rw [h]
        _ = x * f x - a * f x := by field_simp
    linear_combination h1

end Reformulations

/-! ### First Proportional Equation $x f(\lambda x) = x f(x) + a f(\lambda x)$ -/

section FirstProportionalEquation

private lemma norm_inv_lt_one_of_one_lt {𝕜 : Type*} [NormedField 𝕜]
    {lam : 𝕜} (hlam : 1 < ‖lam‖) : ‖lam⁻¹‖ < 1 := by
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ hlam

private lemma ne_zero_of_one_lt_norm {𝕜 : Type*} [NormedField 𝕜]
    {lam : 𝕜} (hlam : 1 < ‖lam‖) : lam ≠ 0 := by
  intro h
  rw [h, norm_zero] at hlam
  linarith

private lemma tendsto_pow_mul_cobounded {𝕜 : Type*} [NormedField 𝕜]
    {lam : 𝕜} (hlam : 1 < ‖lam‖) {x : 𝕜} (hx : x ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ lam ^ n * x) Filter.atTop (Bornology.cobounded 𝕜) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simp only [norm_mul, norm_pow]
  exact (tendsto_pow_atTop_atTop_of_one_lt hlam).atTop_mul_const (norm_pos_iff.mpr hx)

/-- Identification $\mathrm{E}_{1/\lambda}(-a/x) = (a/x; \lambda^{-1})_\infty$ for
$\lVert \lambda \rVert > 1$ over any complete normed field `𝕜`. -/
theorem qExpSecond_inv_eq_qPochhammerInf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {lam : 𝕜} (hlam : 1 < ‖lam‖) (a x : 𝕜) :
    QCalculus.qExpSecond lam⁻¹ (-a / x) = TauCeti.qPochhammerInf (a / x) lam⁻¹ := by
  rw [QCalculus.qExpSecond_eq_qPochhammerInf_neg (norm_inv_lt_one_of_one_lt hlam),
    neg_div, neg_neg]

private lemma mul_qPochhammerInf_div_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {lam : 𝕜} (hlam : 1 < ‖lam‖) (a : 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    x * TauCeti.qPochhammerInf (a / x) lam⁻¹ =
      (x - a) * TauCeti.qPochhammerInf (a / (lam * x)) lam⁻¹ := by
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift (norm_inv_lt_one_of_one_lt hlam) (a / x)
  have hdiv : (a / x) * lam⁻¹ = a / (lam * x) := by ring
  rw [hdiv] at hshift
  calc
    x * TauCeti.qPochhammerInf (a / x) lam⁻¹
      = x * ((1 - a / x) * TauCeti.qPochhammerInf (a / (lam * x)) lam⁻¹) := by rw [hshift]
    _ = (x * (1 - a / x)) * TauCeti.qPochhammerInf (a / (lam * x)) lam⁻¹ := by ring
    _ = (x - a) * TauCeti.qPochhammerInf (a / (lam * x)) lam⁻¹ := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hx]

/-- The infinite $q$-Pochhammer function $f(x) = (a/x; \lambda^{-1})_\infty$ satisfies
$x f(\lambda x) = x f(x) + a f(\lambda x)$ for $\lVert \lambda \rVert > 1$ and $x \ne 0$. -/
theorem qPochhammerInf_inv_satisfies_proportional_eq_first
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {lam : 𝕜} (hlam : 1 < ‖lam‖) (a : 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    x * TauCeti.qPochhammerInf (a / (lam * x)) lam⁻¹ =
      x * TauCeti.qPochhammerInf (a / x) lam⁻¹ +
        a * TauCeti.qPochhammerInf (a / (lam * x)) lam⁻¹ := by
  have hmul := mul_qPochhammerInf_div_eq hlam a hx
  linear_combination -hmul

/-- Euler's second $q$-exponential $f(x) = \mathrm{E}_{1/\lambda}(-a/x)$ satisfies
$x f(\lambda x) = x f(x) + a f(\lambda x)$ for $\lVert \lambda \rVert > 1$ and $x \ne 0$. -/
theorem qExpSecond_inv_satisfies_proportional_eq_first
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {lam : 𝕜} (hlam : 1 < ‖lam‖) (a : 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    x * QCalculus.qExpSecond lam⁻¹ (-a / (lam * x)) =
      x * QCalculus.qExpSecond lam⁻¹ (-a / x) +
        a * QCalculus.qExpSecond lam⁻¹ (-a / (lam * x)) := by
  simp only [qExpSecond_inv_eq_qPochhammerInf hlam]
  exact qPochhammerInf_inv_satisfies_proportional_eq_first hlam a hx

/-- Continuity at $w = 0$ of $w \mapsto (w; q)_\infty$ for $\lVert q \rVert < 1$ over any normed
field `𝕜`. -/
theorem continuousAt_qPochhammerInf_zero {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    ContinuousAt (fun w : 𝕜 ↦ TauCeti.qPochhammerInf w q) 0 := by
  simpa [ContinuousAt] using
    TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq
      (Filter.tendsto_id : Filter.Tendsto (fun w : 𝕜 ↦ w) (nhds 0) (nhds 0))

/-- Boundary behavior $(a/x; \lambda^{-1})_\infty \to 1$ as $x \to \infty$ along
`Bornology.cobounded 𝕜` for $\lVert \lambda \rVert > 1$. -/
theorem tendsto_qPochhammerInf_inv_cobounded {𝕜 : Type*} [NormedField 𝕜]
    {lam : 𝕜} (hlam : 1 < ‖lam‖) (a : 𝕜) :
    Filter.Tendsto (fun x : 𝕜 ↦ TauCeti.qPochhammerInf (a / x) lam⁻¹)
      (Bornology.cobounded 𝕜) (nhds 1) := by
  refine TauCeti.tendsto_qPochhammerInf_of_tendsto_zero (norm_inv_lt_one_of_one_lt hlam) ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [div_eq_mul_inv, norm_mul, norm_inv]
  simpa using (tendsto_const_nhds (x := ‖a‖)).mul
    (tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop)

/-- Boundary behavior $(a/x; \lambda^{-1})_\infty \to 1$ as $x \to +\infty$ on `ℝ` for
$\lambda > 1$. -/
theorem tendsto_qPochhammerInf_inv_atTop {lam : ℝ} (hlam : 1 < lam) (a : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ TauCeti.qPochhammerInf (a / x) lam⁻¹)
      Filter.atTop (nhds 1) := by
  have hlam' : 1 < ‖lam‖ := by rwa [Real.norm_of_nonneg (zero_le_one.trans hlam.le)]
  exact (tendsto_qPochhammerInf_inv_cobounded hlam' a).mono_left
    IsOrderBornology.atTop_le_cobounded

private lemma eq_qPochhammer_mul_iterate_first {𝕜 : Type*} [Field 𝕜]
    {lam : 𝕜} (hlam : lam ≠ 0) (a : 𝕜) (f : 𝕜 → 𝕜)
    (hf : ∀ y ≠ 0, y * f (lam * y) = y * f y + a * f (lam * y))
    {x : 𝕜} (hx : x ≠ 0) (n : ℕ) :
    f x = TauCeti.qPochhammer (a / x) lam⁻¹ n * f (lam ^ n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hyn : lam ^ n * x ≠ 0 := mul_ne_zero (pow_ne_zero n hlam) hx
    have hstep : f (lam ^ n * x) =
        (1 - (a / x) * (lam⁻¹) ^ n) * f (lam ^ (n + 1) * x) := by
      have h1 := hf (lam ^ n * x) hyn
      have h2 : (lam ^ n * x) * f (lam ^ (n + 1) * x) =
          (lam ^ n * x) * f (lam ^ n * x) + a * f (lam ^ (n + 1) * x) := by
        simpa only [pow_succ', mul_assoc] using h1
      apply mul_left_cancel₀ hyn
      have h3 : (lam ^ n * x) * f (lam ^ n * x) =
          (lam ^ n * x - a) * f (lam ^ (n + 1) * x) := by
        linear_combination -h2
      rw [h3, inv_pow]
      field_simp [pow_ne_zero n hlam, hx]
    rw [ih, hstep, TauCeti.qPochhammer_succ, mul_assoc]

private lemma unique_sol_proportional_eq_first_of_tendsto
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {lam : 𝕜} (hlam : 1 < ‖lam‖) (a : 𝕜) (f : 𝕜 → 𝕜)
    (hf : ∀ y ≠ 0, y * f (lam * y) = y * f y + a * f (lam * y))
    {x : 𝕜} (hx : x ≠ 0)
    (hseq : Filter.Tendsto (fun n : ℕ ↦ f (lam ^ n * x)) Filter.atTop (nhds 1)) :
    f x = TauCeti.qPochhammerInf (a / x) lam⁻¹ ∧
      f x = QCalculus.qExpSecond lam⁻¹ (-a / x) := by
  have hlam0 := ne_zero_of_one_lt_norm hlam
  have hlam_inv := norm_inv_lt_one_of_one_lt hlam
  have hprod : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.qPochhammer (a / x) lam⁻¹ n * f (lam ^ n * x))
      Filter.atTop (nhds (TauCeti.qPochhammerInf (a / x) lam⁻¹ * 1)) :=
    (TauCeti.tendsto_qPochhammer hlam_inv (a / x)).mul hseq
  rw [mul_one] at hprod
  have hconst : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.qPochhammer (a / x) lam⁻¹ n * f (lam ^ n * x))
      Filter.atTop (nhds (f x)) := by
    simpa only [← eq_qPochhammer_mul_iterate_first hlam0 a f hf hx] using
      (tendsto_const_nhds (x := f x))
  have hfx : f x = TauCeti.qPochhammerInf (a / x) lam⁻¹ := tendsto_nhds_unique hconst hprod
  exact ⟨hfx, hfx.trans (qExpSecond_inv_eq_qPochhammerInf hlam a x).symm⟩

/-- Uniqueness for the first proportional equation over a complete normed field `𝕜`: if
$\lVert \lambda \rVert > 1$, $x f(\lambda x) = x f(x) + a f(\lambda x)$ for all $x \ne 0$, and
$f(x) \to 1$ along `Bornology.cobounded 𝕜`, then
$f(x) = (a/x; \lambda^{-1})_\infty = \mathrm{E}_{1/\lambda}(-a/x)$ for all $x \ne 0$. -/
theorem unique_sol_proportional_eq_first
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {lam : 𝕜} (hlam : 1 < ‖lam‖) (a : 𝕜) (f : 𝕜 → 𝕜)
    (hf : ∀ x ≠ 0, x * f (lam * x) = x * f x + a * f (lam * x))
    (hlim : Filter.Tendsto f (Bornology.cobounded 𝕜) (nhds 1))
    {x : 𝕜} (hx : x ≠ 0) :
    f x = TauCeti.qPochhammerInf (a / x) lam⁻¹ ∧
      f x = QCalculus.qExpSecond lam⁻¹ (-a / x) :=
  unique_sol_proportional_eq_first_of_tendsto hlam a f hf hx
    (hlim.comp (tendsto_pow_mul_cobounded hlam hx))

/-- Real specialization of uniqueness for the first proportional equation: if $\lambda > 1$,
$x f(\lambda x) = x f(x) + a f(\lambda x)$ for all $x \ne 0$, and $f(x) \to 1$ as
$x \to +\infty$, then $f(x) = (a/x; \lambda^{-1})_\infty = \mathrm{E}_{1/\lambda}(-a/x)$ for
all $x > 0$. -/
theorem unique_sol_proportional_eq_first_real
    {lam : ℝ} (hlam : 1 < lam) (a : ℝ) (f : ℝ → ℝ)
    (hf : ∀ x ≠ 0, x * f (lam * x) = x * f x + a * f (lam * x))
    (hlim : Filter.Tendsto f Filter.atTop (nhds 1))
    {x : ℝ} (hx : 0 < x) :
    f x = TauCeti.qPochhammerInf (a / x) lam⁻¹ ∧
      f x = QCalculus.qExpSecond lam⁻¹ (-a / x) := by
  have hlam' : 1 < ‖lam‖ := by rwa [Real.norm_of_nonneg (zero_le_one.trans hlam.le)]
  exact unique_sol_proportional_eq_first_of_tendsto hlam' a f hf hx.ne'
    (hlim.comp ((tendsto_pow_atTop_atTop_of_one_lt hlam).atTop_mul_const hx))

end FirstProportionalEquation

/-! ### Second Proportional Equation $a f(x) = x f(x) - x f(\lambda x)$ -/

section SecondProportionalEquation

private lemma norm_div_lt_one_of_norm_lt {𝕜 : Type*} [NormedField 𝕜]
    {a x : 𝕜} (hax : ‖a‖ < ‖x‖) : ‖a / x‖ < 1 := by
  have hx : 0 < ‖x‖ := (norm_nonneg a).trans_lt hax
  rw [norm_div, div_lt_one hx]
  exact hax

private lemma ne_zero_of_norm_lt {𝕜 : Type*} [NormedField 𝕜]
    {a x : 𝕜} (hax : ‖a‖ < ‖x‖) : x ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg a).trans_lt hax)

/-- Identification $\mathrm{e}_{1/\lambda}(a/x) = (a/x; \lambda^{-1})_\infty^{-1}$ for
$\lVert \lambda \rVert > 1$ and $\lVert a \rVert < \lVert x \rVert$ over any complete normed field
`𝕜`. -/
theorem qExpFirst_inv_eq_inv_qPochhammerInf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {lam : 𝕜} (hlam : 1 < ‖lam‖) {a x : 𝕜} (hax : ‖a‖ < ‖x‖) :
    QCalculus.qExpFirst lam⁻¹ (a / x) = (TauCeti.qPochhammerInf (a / x) lam⁻¹)⁻¹ :=
  QCalculus.qExpFirst_eq_inv_qPochhammerInf (norm_inv_lt_one_of_one_lt hlam)
    (norm_div_lt_one_of_norm_lt hax)

/-- The reciprocal infinite $q$-Pochhammer function $g(x) = (a/x; \lambda^{-1})_\infty^{-1}$
satisfies $a g(x) = x g(x) - x g(\lambda x)$ for $\lVert \lambda \rVert > 1$ and
$\lVert a \rVert < \lVert x \rVert$. -/
theorem inv_qPochhammerInf_satisfies_proportional_eq_second
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {lam : 𝕜} (hlam : 1 < ‖lam‖) {a x : 𝕜} (hax : ‖a‖ < ‖x‖) :
    a * (TauCeti.qPochhammerInf (a / x) lam⁻¹)⁻¹ =
      x * (TauCeti.qPochhammerInf (a / x) lam⁻¹)⁻¹ -
        x * (TauCeti.qPochhammerInf (a / (lam * x)) lam⁻¹)⁻¹ := by
  have hx : x ≠ 0 := ne_zero_of_norm_lt hax
  have hlam_inv := norm_inv_lt_one_of_one_lt hlam
  have hax1 : ‖a / x‖ < 1 := norm_div_lt_one_of_norm_lt hax
  have hlam_ax1 : ‖a / (lam * x)‖ < 1 := by
    have hnorm_lamx : ‖a‖ < ‖lam * x‖ := by
      rw [norm_mul]
      exact hax.trans_le (le_mul_of_one_le_left (norm_nonneg x) hlam.le)
    exact norm_div_lt_one_of_norm_lt hnorm_lamx
  have hPx : TauCeti.qPochhammerInf (a / x) (1 / lam) ≠ 0 := by
    simpa only [one_div] using TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hlam_inv hax1
  have hPlamx : TauCeti.qPochhammerInf (a / (x * lam)) (1 / lam) ≠ 0 := by
    simpa only [one_div, mul_comm lam x] using
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hlam_inv hlam_ax1
  have hmul : x * TauCeti.qPochhammerInf (a / x) (1 / lam) =
      (x - a) * TauCeti.qPochhammerInf (a / (x * lam)) (1 / lam) := by
    simpa only [one_div, mul_comm lam x] using mul_qPochhammerInf_div_eq hlam a hx
  field_simp [hPx, hPlamx]
  linear_combination hmul

/-- Euler's first $q$-exponential $g(x) = \mathrm{e}_{1/\lambda}(a/x)$ satisfies
$a g(x) = x g(x) - x g(\lambda x)$ for $\lVert \lambda \rVert > 1$ and
$\lVert a \rVert < \lVert x \rVert$. -/
theorem qExpFirst_inv_satisfies_proportional_eq_second
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {lam : 𝕜} (hlam : 1 < ‖lam‖) {a x : 𝕜} (hax : ‖a‖ < ‖x‖) :
    a * QCalculus.qExpFirst lam⁻¹ (a / x) =
      x * QCalculus.qExpFirst lam⁻¹ (a / x) -
        x * QCalculus.qExpFirst lam⁻¹ (a / (lam * x)) := by
  have hlamx : ‖a‖ < ‖lam * x‖ := by
    rw [norm_mul]
    exact hax.trans_le (le_mul_of_one_le_left (norm_nonneg x) hlam.le)
  rw [qExpFirst_inv_eq_inv_qPochhammerInf hlam hax,
    qExpFirst_inv_eq_inv_qPochhammerInf hlam hlamx]
  exact inv_qPochhammerInf_satisfies_proportional_eq_second hlam hax

/-- Boundary behavior $(a/x; \lambda^{-1})_\infty^{-1} \to 1$ as $x \to \infty$ along
`Bornology.cobounded 𝕜` for $\lVert \lambda \rVert > 1$. -/
theorem tendsto_inv_qPochhammerInf_cobounded {𝕜 : Type*} [NormedField 𝕜]
    {lam : 𝕜} (hlam : 1 < ‖lam‖) (a : 𝕜) :
    Filter.Tendsto (fun x : 𝕜 ↦ (TauCeti.qPochhammerInf (a / x) lam⁻¹)⁻¹)
      (Bornology.cobounded 𝕜) (nhds 1) := by
  simpa using (tendsto_qPochhammerInf_inv_cobounded hlam a).inv₀ one_ne_zero

/-- Boundary behavior $(a/x; \lambda^{-1})_\infty^{-1} \to 1$ as $x \to +\infty$ on `ℝ` for
$\lambda > 1$. -/
theorem tendsto_inv_qPochhammerInf_atTop {lam : ℝ} (hlam : 1 < lam) (a : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ (TauCeti.qPochhammerInf (a / x) lam⁻¹)⁻¹)
      Filter.atTop (nhds 1) := by
  simpa using (tendsto_qPochhammerInf_inv_atTop hlam a).inv₀ one_ne_zero

private lemma iterate_eq_qPochhammer_mul_second {𝕜 : Type*} [Field 𝕜]
    {lam : 𝕜} (hlam0 : lam ≠ 0) (a : 𝕜) (f : 𝕜 → 𝕜) (P : 𝕜 → Prop)
    (hP_step : ∀ y, P y → P (lam * y))
    (hP_ne : ∀ y, P y → y ≠ 0)
    (hf : ∀ y, P y → a * f y = y * f y - y * f (lam * y))
    {x : 𝕜} (hxP : P x) (n : ℕ) :
    f (lam ^ n * x) = TauCeti.qPochhammer (a / x) lam⁻¹ n * f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hPn : P (lam ^ n * x) := by
      clear ih
      induction n with
      | zero => simpa using hxP
      | succ k ihk =>
        rw [pow_succ', mul_assoc]
        exact hP_step _ ihk
    have hyn : lam ^ n * x ≠ 0 := hP_ne _ hPn
    have hx_ne : x ≠ 0 := hP_ne x hxP
    have hstep : f (lam ^ (n + 1) * x) =
        (1 - (a / x) * (lam⁻¹) ^ n) * f (lam ^ n * x) := by
      have h1 := hf (lam ^ n * x) hPn
      have h2 : (lam ^ n * x) * f (lam ^ (n + 1) * x) =
          (lam ^ n * x) * f (lam ^ n * x) - a * f (lam ^ n * x) := by
        have h1' : a * f (lam ^ n * x) =
            (lam ^ n * x) * f (lam ^ n * x) - (lam ^ n * x) * f (lam ^ (n + 1) * x) := by
          simpa only [pow_succ', mul_assoc] using h1
        linear_combination h1'
      apply mul_left_cancel₀ hyn
      rw [h2, inv_pow]
      field_simp [pow_ne_zero n hlam0, hx_ne]
    rw [hstep, ih, TauCeti.qPochhammer_succ]
    ring

private lemma unique_sol_proportional_eq_second_of_tendsto
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {lam : 𝕜} (hlam : 1 < ‖lam‖) (a : 𝕜) (f : 𝕜 → 𝕜) (P : 𝕜 → Prop)
    (hP_step : ∀ y, P y → P (lam * y))
    (hP_ne : ∀ y, P y → y ≠ 0)
    (hf : ∀ y, P y → a * f y = y * f y - y * f (lam * y))
    {x : 𝕜} (hxP : P x) (hax : ‖a‖ < ‖x‖)
    (hseq : Filter.Tendsto (fun n : ℕ ↦ f (lam ^ n * x)) Filter.atTop (nhds 1)) :
    f x = (TauCeti.qPochhammerInf (a / x) lam⁻¹)⁻¹ ∧
      f x = QCalculus.qExpFirst lam⁻¹ (a / x) := by
  have hlam0 := ne_zero_of_one_lt_norm hlam
  have hlam_inv := norm_inv_lt_one_of_one_lt hlam
  have hprod : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.qPochhammer (a / x) lam⁻¹ n * f x)
      Filter.atTop (nhds (TauCeti.qPochhammerInf (a / x) lam⁻¹ * f x)) :=
    (TauCeti.tendsto_qPochhammer hlam_inv (a / x)).mul_const (f x)
  have hseq' : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.qPochhammer (a / x) lam⁻¹ n * f x)
      Filter.atTop (nhds 1) := by
    simpa only [← iterate_eq_qPochhammer_mul_second hlam0 a f P hP_step hP_ne hf hxP] using hseq
  have hmul_one : TauCeti.qPochhammerInf (a / x) lam⁻¹ * f x = 1 :=
    tendsto_nhds_unique hprod hseq'
  have hfx : f x = (TauCeti.qPochhammerInf (a / x) lam⁻¹)⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul_one
  exact ⟨hfx, hfx.trans (qExpFirst_inv_eq_inv_qPochhammerInf hlam hax).symm⟩

/-- Uniqueness for the second proportional equation on $\lVert a \rVert < \lVert x \rVert$ over a
complete normed field `𝕜`: if $\lVert \lambda \rVert > 1$, $a f(y) = y f(y) - y f(\lambda y)$
for all $\lVert a \rVert < \lVert y \rVert$, and $f(y) \to 1$ along `Bornology.cobounded 𝕜`, then
$f(x) = (a/x; \lambda^{-1})_\infty^{-1} = \mathrm{e}_{1/\lambda}(a/x)$ for all
$\lVert a \rVert < \lVert x \rVert$. -/
theorem unique_sol_proportional_eq_second
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {lam : 𝕜} (hlam : 1 < ‖lam‖) (a : 𝕜) (f : 𝕜 → 𝕜)
    (hf : ∀ y, ‖a‖ < ‖y‖ → a * f y = y * f y - y * f (lam * y))
    (hlim : Filter.Tendsto f (Bornology.cobounded 𝕜) (nhds 1))
    {x : 𝕜} (hax : ‖a‖ < ‖x‖) :
    f x = (TauCeti.qPochhammerInf (a / x) lam⁻¹)⁻¹ ∧
      f x = QCalculus.qExpFirst lam⁻¹ (a / x) := by
  have hP_step : ∀ y : 𝕜, ‖a‖ < ‖y‖ → ‖a‖ < ‖lam * y‖ := by
    intro y hy
    rw [norm_mul]
    exact hy.trans_le (le_mul_of_one_le_left (norm_nonneg y) hlam.le)
  exact unique_sol_proportional_eq_second_of_tendsto hlam a f (fun y ↦ ‖a‖ < ‖y‖)
    hP_step (fun _ hy ↦ ne_zero_of_norm_lt hy) hf hax hax
    (hlim.comp (tendsto_pow_mul_cobounded hlam (ne_zero_of_norm_lt hax)))

/-- Real specialization of uniqueness for the second proportional equation on $\lvert a \rvert < x$:
if $\lambda > 1$, $a f(y) = y f(y) - y f(\lambda y)$ for all $\lvert a \rvert < y$, and
$f(y) \to 1$ as $y \to +\infty$, then
$f(x) = (a/x; \lambda^{-1})_\infty^{-1} = \mathrm{e}_{1/\lambda}(a/x)$ for all
$\lvert a \rvert < x$. -/
theorem unique_sol_proportional_eq_second_real
    {lam : ℝ} (hlam : 1 < lam) (a : ℝ) (f : ℝ → ℝ)
    (hf : ∀ y, |a| < y → a * f y = y * f y - y * f (lam * y))
    (hlim : Filter.Tendsto f Filter.atTop (nhds 1))
    {x : ℝ} (hax : |a| < x) :
    f x = (TauCeti.qPochhammerInf (a / x) lam⁻¹)⁻¹ ∧
      f x = QCalculus.qExpFirst lam⁻¹ (a / x) := by
  have hx : 0 < x := (abs_nonneg a).trans_lt hax
  have hlam' : 1 < ‖lam‖ := by rwa [Real.norm_of_nonneg (zero_le_one.trans hlam.le)]
  have hax' : ‖a‖ < ‖x‖ := by rwa [Real.norm_eq_abs, Real.norm_of_nonneg hx.le]
  have hP_step : ∀ y : ℝ, |a| < y → |a| < lam * y := by
    intro y hy
    have hy_pos : 0 < y := (abs_nonneg a).trans_lt hy
    exact hy.trans_le (le_mul_of_one_le_left hy_pos.le hlam.le)
  have hP_ne : ∀ y : ℝ, |a| < y → y ≠ 0 :=
    fun y hy ↦ ((abs_nonneg a).trans_lt hy).ne'
  exact unique_sol_proportional_eq_second_of_tendsto hlam' a f (fun y ↦ |a| < y)
    hP_step hP_ne hf hax hax'
    (hlim.comp ((tendsto_pow_atTop_atTop_of_one_lt hlam).atTop_mul_const hx))

private lemma vanish_pow_succ_mul_of_punctured_second {𝕜 : Type*} [Field 𝕜]
    {lam a : 𝕜} (hlam0 : lam ≠ 0) (ha : a ≠ 0) (f : 𝕜 → 𝕜)
    (hf : ∀ x ≠ 0, a * f x = x * f x - x * f (lam * x)) (n : ℕ) :
    f (lam ^ (n + 1) * a) = 0 := by
  induction n with
  | zero =>
    have h1 := hf a ha
    have h2 : a * f (lam * a) = 0 := by linear_combination h1
    simpa using (mul_eq_zero.mp h2).resolve_left ha
  | succ n ih =>
    have hyn : lam ^ (n + 1) * a ≠ 0 := mul_ne_zero (pow_ne_zero _ hlam0) ha
    have h1 := hf (lam ^ (n + 1) * a) hyn
    have hpow : lam * (lam ^ (n + 1) * a) = lam ^ (n + 2) * a := by ring
    rw [ih, hpow] at h1
    simp only [mul_zero, zero_sub] at h1
    have h2 : (lam ^ (n + 1) * a) * f (lam ^ (n + 2) * a) = 0 := by
      simpa using h1.symm
    exact (mul_eq_zero.mp h2).resolve_left hyn

/-- Obstruction on the full punctured space $\mathbb{k} \setminus \{0\}$: when $a \ne 0$ and
$\lVert \lambda \rVert > 1$, no total function $f : \mathbb{k} \to \mathbb{k}$ satisfies both
$a f(x) = x f(x) - x f(\lambda x)$ for all $x \ne 0$ and $f(x) \to 1$ along
`Bornology.cobounded 𝕜`, because evaluating at the pole $x = a$ forces $f(\lambda^n a) = 0$ for
all $n \ge 1$. -/
theorem not_exists_punctured_sol_proportional_eq_second
    {𝕜 : Type*} [NormedField 𝕜] {lam : 𝕜} (hlam : 1 < ‖lam‖) {a : 𝕜} (ha : a ≠ 0) :
    ¬ ∃ f : 𝕜 → 𝕜,
      (∀ x ≠ 0, a * f x = x * f x - x * f (lam * x)) ∧
      Filter.Tendsto f (Bornology.cobounded 𝕜) (nhds 1) := by
  rintro ⟨f, hf, hlim⟩
  have hlam0 := ne_zero_of_one_lt_norm hlam
  have hzero : Filter.Tendsto (fun n : ℕ ↦ f (lam ^ (n + 1) * a)) Filter.atTop (nhds 0) := by
    simp only [vanish_pow_succ_mul_of_punctured_second hlam0 ha f hf]
    exact tendsto_const_nhds
  have hone : Filter.Tendsto (fun n : ℕ ↦ f (lam ^ (n + 1) * a)) Filter.atTop (nhds 1) :=
    hlim.comp ((tendsto_pow_mul_cobounded hlam ha).comp (Filter.tendsto_add_atTop_nat 1))
  exact zero_ne_one (tendsto_nhds_unique hzero hone)

/-- Real specialization of the punctured-line obstruction: for $\lambda > 1$ and $a > 0$, no
function $f : \mathbb{R} \to \mathbb{R}$ satisfies $a f(x) = x f(x) - x f(\lambda x)$ for all
$x \ne 0$ together with $f(x) \to 1$ as $x \to +\infty$. -/
theorem not_exists_punctured_sol_proportional_eq_second_real
    {lam : ℝ} (hlam : 1 < lam) {a : ℝ} (ha : 0 < a) :
    ¬ ∃ f : ℝ → ℝ,
      (∀ x ≠ 0, a * f x = x * f x - x * f (lam * x)) ∧
      Filter.Tendsto f Filter.atTop (nhds 1) := by
  rintro ⟨f, hf, hlim⟩
  have hzero : Filter.Tendsto (fun n : ℕ ↦ f (lam ^ (n + 1) * a)) Filter.atTop (nhds 0) := by
    simp only [vanish_pow_succ_mul_of_punctured_second (by linarith) ha.ne' f hf]
    exact tendsto_const_nhds
  have hone : Filter.Tendsto (fun n : ℕ ↦ f (lam ^ (n + 1) * a)) Filter.atTop (nhds 1) :=
    hlim.comp (((tendsto_pow_atTop_atTop_of_one_lt hlam).comp
      (Filter.tendsto_add_atTop_nat 1)).atTop_mul_const ha)
  exact zero_ne_one (tendsto_nhds_unique hzero hone)

end SecondProportionalEquation

/-! ### Iterated $\lambda$-Derivatives and $\lambda$-Integrals of $(ax; \lambda)_\infty^{\pm 1}$ -/

section IteratedOperators

/-- Iterated $\lambda$-derivative of $t \mapsto (at; \lambda)_\infty$:
$\mathbf{D}_\lambda^n (ax; \lambda)_\infty =
  \frac{(ax; \lambda)_\infty}{\lambda^{\binom{n}{2}} x^n (ax; \lambda)_n}$
for $\lVert \lambda \rVert < 1$, $\lambda \ne 0$, $x \ne 0$, and $(ax; \lambda)_n \ne 0$. -/
theorem iterate_lambdaDeriv_qPochhammerInf
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {lam : 𝕜} (hlam_norm : ‖lam‖ < 1) (hlam0 : lam ≠ 0) (a : 𝕜) (n : ℕ)
    {x : 𝕜} (hx : x ≠ 0) (hqP : TauCeti.qPochhammer (a * x) lam n ≠ 0) :
    (lambdaDeriv lam)^[n] (fun t ↦ TauCeti.qPochhammerInf (a * t) lam) x =
      TauCeti.qPochhammerInf (a * x) lam /
        (lam ^ (n.choose 2) * x ^ n * TauCeti.qPochhammer (a * x) lam n) := by
  rw [iterate_lambdaDeriv hlam0 (fun t ↦ TauCeti.qPochhammerInf (a * t) lam) n hx]
  have hshift := TauCeti.qPochhammerInf_eq_qPochhammer_mul hlam_norm (a * x) n
  have hmul : a * (lam ^ n * x) = a * x * lam ^ n := by ring
  rw [hmul]
  have hden : lam ^ (n.choose 2) * x ^ n ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hlam0) (pow_ne_zero _ hx)
  field_simp [hden, hqP]
  rw [hshift]
  ring

/-- Iterated $\lambda$-derivative of $t \mapsto (at; \lambda)_\infty$ under $\lVert ax \rVert < 1$:
$\mathbf{D}_\lambda^n (ax; \lambda)_\infty =
  \frac{(ax; \lambda)_\infty}{\lambda^{\binom{n}{2}} x^n (ax; \lambda)_n}$. -/
theorem iterate_lambdaDeriv_qPochhammerInf_of_norm_lt_one
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {lam : 𝕜} (hlam_norm : ‖lam‖ < 1) (hlam0 : lam ≠ 0) (a : 𝕜) (n : ℕ)
    {x : 𝕜} (hx : x ≠ 0) (hax : ‖a * x‖ < 1) :
    (lambdaDeriv lam)^[n] (fun t ↦ TauCeti.qPochhammerInf (a * t) lam) x =
      TauCeti.qPochhammerInf (a * x) lam /
        (lam ^ (n.choose 2) * x ^ n * TauCeti.qPochhammer (a * x) lam n) := by
  refine iterate_lambdaDeriv_qPochhammerInf hlam_norm hlam0 a n hx ?_
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k _ hk
  have hlt : ‖a * x * lam ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg lam) hlam_norm.le)).trans_lt hax
  rw [hk, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Iterated $\lambda$-derivative of $t \mapsto (at; \lambda)_\infty^{-1}$:
$\mathbf{D}_\lambda^n \frac{1}{(ax; \lambda)_\infty} =
  \frac{(ax; \lambda)_n}{\lambda^{\binom{n}{2}} x^n (ax; \lambda)_\infty}$
for $\lVert \lambda \rVert < 1$, $\lambda \ne 0$, $x \ne 0$, and $(ax; \lambda)_\infty \ne 0$. -/
theorem iterate_lambdaDeriv_inv_qPochhammerInf
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {lam : 𝕜} (hlam_norm : ‖lam‖ < 1) (hlam0 : lam ≠ 0) (a : 𝕜) (n : ℕ)
    {x : 𝕜} (hx : x ≠ 0) (hInf : TauCeti.qPochhammerInf (a * x) lam ≠ 0) :
    (lambdaDeriv lam)^[n] (fun t ↦ (TauCeti.qPochhammerInf (a * t) lam)⁻¹) x =
      TauCeti.qPochhammer (a * x) lam n /
        (lam ^ (n.choose 2) * x ^ n * TauCeti.qPochhammerInf (a * x) lam) := by
  rw [iterate_lambdaDeriv hlam0 (fun t ↦ (TauCeti.qPochhammerInf (a * t) lam)⁻¹) n hx]
  have hshift := TauCeti.qPochhammerInf_eq_qPochhammer_mul hlam_norm (a * x) n
  have hmul : a * (lam ^ n * x) = a * x * lam ^ n := by ring
  rw [hmul]
  have hInf_n : TauCeti.qPochhammerInf (a * x * lam ^ n) lam ≠ 0 := by
    rw [hshift] at hInf
    exact right_ne_zero_of_mul hInf
  have hden : lam ^ (n.choose 2) * x ^ n ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hlam0) (pow_ne_zero _ hx)
  field_simp [hden, hInf, hInf_n]
  rw [hshift]
  ring

/-- Iterated $\lambda$-derivative of $t \mapsto (at; \lambda)_\infty^{-1}$ under
$\lVert ax \rVert < 1$:
$\mathbf{D}_\lambda^n \frac{1}{(ax; \lambda)_\infty} =
  \frac{(ax; \lambda)_n}{\lambda^{\binom{n}{2}} x^n (ax; \lambda)_\infty}$. -/
theorem iterate_lambdaDeriv_inv_qPochhammerInf_of_norm_lt_one
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {lam : 𝕜} (hlam_norm : ‖lam‖ < 1) (hlam0 : lam ≠ 0) (a : 𝕜) (n : ℕ)
    {x : 𝕜} (hx : x ≠ 0) (hax : ‖a * x‖ < 1) :
    (lambdaDeriv lam)^[n] (fun t ↦ (TauCeti.qPochhammerInf (a * t) lam)⁻¹) x =
      TauCeti.qPochhammer (a * x) lam n /
        (lam ^ (n.choose 2) * x ^ n * TauCeti.qPochhammerInf (a * x) lam) :=
  iterate_lambdaDeriv_inv_qPochhammerInf hlam_norm hlam0 a n hx
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hlam_norm hax)

private lemma qPochhammer_mul_div_pow_eq {𝕜 : Type*} [Field 𝕜]
    {lam : 𝕜} (hlam0 : lam ≠ 0) (a : 𝕜) (n : ℕ) (x : 𝕜) :
    TauCeti.qPochhammer (a * (x / lam ^ n)) lam n =
      TauCeti.qPochhammer (lam⁻¹ * a * x) lam⁻¹ n := by
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
  conv_rhs => rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  have hsub : 1 + (n - 1 - k) = n - k := by omega
  have hadd : (n - k) + k = n := by omega
  congr 1
  calc
    a * (x / lam ^ n) * lam ^ k
      = a * x * (lam ^ k / lam ^ n) := by ring
    _ = a * x * (lam ^ k / lam ^ ((n - k) + k)) := by rw [hadd]
    _ = a * x * (lam⁻¹) ^ (n - k) := by
      rw [pow_add, div_mul_cancel_right₀ (pow_ne_zero k hlam0), inv_pow]
    _ = a * x * (lam⁻¹) ^ (1 + (n - 1 - k)) := by rw [hsub]
    _ = (lam⁻¹ * a * x) * (lam⁻¹) ^ (n - 1 - k) := by
      rw [pow_add, pow_one]
      ring

private lemma qPochhammerInf_mul_div_pow_eq
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {lam : 𝕜} (hlam_norm : ‖lam‖ < 1) (hlam0 : lam ≠ 0) (a : 𝕜) (n : ℕ) (x : 𝕜) :
    TauCeti.qPochhammerInf (a * (x / lam ^ n)) lam =
      TauCeti.qPochhammer (lam⁻¹ * a * x) lam⁻¹ n * TauCeti.qPochhammerInf (a * x) lam := by
  have hshift := TauCeti.qPochhammerInf_eq_qPochhammer_mul hlam_norm (a * (x / lam ^ n)) n
  have hcancel : a * (x / lam ^ n) * lam ^ n = a * x := by
    rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero n hlam0)]
  rw [hcancel, qPochhammer_mul_div_pow_eq hlam0] at hshift
  exact hshift

/-- Iterated $\lambda$-integral of $t \mapsto (at; \lambda)_\infty$:
$\widehat{\mathrm{I}}_\lambda^n (ax; \lambda)_\infty =
  \frac{x^n}{\lambda^{\binom{n+1}{2}}} (\lambda^{-1} ax; \lambda^{-1})_n (ax; \lambda)_\infty$
for all $n \in \mathbb{N}$, $\lVert \lambda \rVert < 1$, $\lambda \ne 0$, and $x : \mathbb{k}$. -/
theorem iterate_lambdaIntegral_qPochhammerInf
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {lam : 𝕜} (hlam_norm : ‖lam‖ < 1) (hlam0 : lam ≠ 0) (a : 𝕜) (n : ℕ) (x : 𝕜) :
    (lambdaIntegral lam)^[n] (fun t ↦ TauCeti.qPochhammerInf (a * t) lam) x =
      (x ^ n / lam ^ ((n + 1).choose 2)) *
        TauCeti.qPochhammer (lam⁻¹ * a * x) lam⁻¹ n *
        TauCeti.qPochhammerInf (a * x) lam := by
  rw [iterate_lambdaIntegral lam (fun t ↦ TauCeti.qPochhammerInf (a * t) lam) n x,
    qPochhammerInf_mul_div_pow_eq hlam_norm hlam0 a n x, ← mul_assoc]

/-- Iterated $\lambda$-integral of $t \mapsto (at; \lambda)_\infty^{-1}$:
$\widehat{\mathrm{I}}_\lambda^n \frac{1}{(ax; \lambda)_\infty} =
  \frac{x^n}{\lambda^{\binom{n+1}{2}} (\lambda^{-1} ax; \lambda^{-1})_n (ax; \lambda)_\infty}$
for all $n \in \mathbb{N}$, $\lVert \lambda \rVert < 1$, $\lambda \ne 0$,
$(\lambda^{-1} ax; \lambda^{-1})_n \ne 0$, and $(ax; \lambda)_\infty \ne 0$. -/
theorem iterate_lambdaIntegral_inv_qPochhammerInf
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {lam : 𝕜} (hlam_norm : ‖lam‖ < 1) (hlam0 : lam ≠ 0) (a : 𝕜) (n : ℕ) (x : 𝕜)
    (hqP : TauCeti.qPochhammer (lam⁻¹ * a * x) lam⁻¹ n ≠ 0)
    (hInf : TauCeti.qPochhammerInf (a * x) lam ≠ 0) :
    (lambdaIntegral lam)^[n] (fun t ↦ (TauCeti.qPochhammerInf (a * t) lam)⁻¹) x =
      x ^ n /
        (lam ^ ((n + 1).choose 2) *
          TauCeti.qPochhammer (lam⁻¹ * a * x) lam⁻¹ n *
          TauCeti.qPochhammerInf (a * x) lam) := by
  rw [iterate_lambdaIntegral lam (fun t ↦ (TauCeti.qPochhammerInf (a * t) lam)⁻¹) n x,
    qPochhammerInf_mul_div_pow_eq hlam_norm hlam0 a n x]
  have hden : lam ^ ((n + 1).choose 2) ≠ 0 := pow_ne_zero _ hlam0
  have hprod : lam ^ ((n + 1).choose 2) *
      TauCeti.qPochhammer (lam⁻¹ * a * x) lam⁻¹ n *
      TauCeti.qPochhammerInf (a * x) lam ≠ 0 :=
    mul_ne_zero (mul_ne_zero hden hqP) hInf
  refine eq_div_of_mul_eq hprod ?_
  calc
    (x ^ n / lam ^ ((n + 1).choose 2)) *
        (TauCeti.qPochhammer (lam⁻¹ * a * x) lam⁻¹ n * TauCeti.qPochhammerInf (a * x) lam)⁻¹ *
        (lam ^ ((n + 1).choose 2) * TauCeti.qPochhammer (lam⁻¹ * a * x) lam⁻¹ n *
          TauCeti.qPochhammerInf (a * x) lam)
      = (x ^ n / lam ^ ((n + 1).choose 2)) * lam ^ ((n + 1).choose 2) *
          ((TauCeti.qPochhammer (lam⁻¹ * a * x) lam⁻¹ n * TauCeti.qPochhammerInf (a * x) lam)⁻¹ *
            (TauCeti.qPochhammer (lam⁻¹ * a * x) lam⁻¹ n *
              TauCeti.qPochhammerInf (a * x) lam)) := by
          ring
    _ = x ^ n * 1 := by
          rw [div_mul_cancel₀ _ hden, inv_mul_cancel₀ (mul_ne_zero hqP hInf)]
    _ = x ^ n := mul_one _

end IteratedOperators

/-! ### Non-Vacuity and Concrete Benchmark Witnesses -/

section Witnesses

/-- Real benchmark witness for both proportional equations: for $\lambda = 2$, $a = 1$, and
$x = 3$, $f(t) = (1/t; 1/2)_\infty = \mathrm{E}_{1/2}(-1/t)$ and
$g(t) = (1/t; 1/2)_\infty^{-1} = \mathrm{e}_{1/2}(1/t)$ satisfy their respective proportional
equations, boundary limits at $+\infty$, and uniqueness characterizations. -/
theorem proportionalEq_benchmark_witness_real :
    let f : ℝ → ℝ := fun t ↦ TauCeti.qPochhammerInf (1 / t) (2 : ℝ)⁻¹
    let g : ℝ → ℝ := fun t ↦ (TauCeti.qPochhammerInf (1 / t) (2 : ℝ)⁻¹)⁻¹
    (f 3 = QCalculus.qExpSecond (2 : ℝ)⁻¹ (-1 / 3) ∧ f 3 ≠ 0) ∧
      (g 3 = QCalculus.qExpFirst (2 : ℝ)⁻¹ (1 / 3) ∧ g 3 ≠ 0) ∧
      ((unique_sol_proportional_eq_first_real (by norm_num : (1 : ℝ) < 2) 1 f
          (fun t ht ↦ qPochhammerInf_inv_satisfies_proportional_eq_first
            (by norm_num : 1 < ‖(2 : ℝ)‖) 1 ht)
          (tendsto_qPochhammerInf_inv_atTop (by norm_num : (1 : ℝ) < 2) 1)
          (by norm_num : (0 : ℝ) < 3)).2 =
        (qExpSecond_inv_eq_qPochhammerInf (by norm_num : 1 < ‖(2 : ℝ)‖) 1 3).symm) ∧
      ((unique_sol_proportional_eq_second_real (by norm_num : (1 : ℝ) < 2) 1 g
          (fun t ht ↦ inv_qPochhammerInf_satisfies_proportional_eq_second
            (by norm_num : 1 < ‖(2 : ℝ)‖)
            (by simpa [Real.norm_eq_abs,
              Real.norm_of_nonneg ((abs_nonneg 1).trans_lt ht).le] using ht))
          (tendsto_inv_qPochhammerInf_atTop (by norm_num : (1 : ℝ) < 2) 1)
          (by norm_num : |(1 : ℝ)| < 3)).2 =
        (qExpFirst_inv_eq_inv_qPochhammerInf (by norm_num : 1 < ‖(2 : ℝ)‖)
          (by norm_num : ‖(1 : ℝ)‖ < ‖(3 : ℝ)‖)).symm) := by
  have hlam : 1 < ‖(2 : ℝ)‖ := by norm_num
  have hq : ‖(2 : ℝ)⁻¹‖ < 1 := by norm_num
  have hne : TauCeti.qPochhammerInf (1 / 3 : ℝ) (2 : ℝ)⁻¹ ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  refine ⟨⟨(qExpSecond_inv_eq_qPochhammerInf hlam 1 3).symm, hne⟩,
    ⟨(qExpFirst_inv_eq_inv_qPochhammerInf hlam (by norm_num)).symm, inv_ne_zero hne⟩,
    rfl, rfl⟩

/-- Complex benchmark witness for both proportional equations with $\lambda = 2\mathrm{i}$,
$a = 1$, and $x = 2$: $f(t) = (1/t; (2\mathrm{i})^{-1})_\infty =
  \mathrm{E}_{(2\mathrm{i})^{-1}}(-1/t)$
and $g(t) = (1/t; (2\mathrm{i})^{-1})_\infty^{-1} = \mathrm{e}_{(2\mathrm{i})^{-1}}(1/t)$
satisfy their respective proportional equations, boundary limits along `Bornology.cobounded ℂ`,
and uniqueness characterizations on `ℂ`. -/
theorem proportionalEq_benchmark_witness_complex :
    let lam : ℂ := 2 * Complex.I
    let f : ℂ → ℂ := fun t ↦ TauCeti.qPochhammerInf (1 / t) lam⁻¹
    let g : ℂ → ℂ := fun t ↦ (TauCeti.qPochhammerInf (1 / t) lam⁻¹)⁻¹
    (f 2 = QCalculus.qExpSecond lam⁻¹ (-1 / 2) ∧ f 2 ≠ 0) ∧
      (g 2 = QCalculus.qExpFirst lam⁻¹ (1 / 2) ∧ g 2 ≠ 0) ∧
      ((unique_sol_proportional_eq_first
          (by rw [norm_mul, Complex.norm_I, mul_one]; norm_num : 1 < ‖lam‖) 1 f
          (fun t ht ↦ qPochhammerInf_inv_satisfies_proportional_eq_first
            (by rw [norm_mul, Complex.norm_I, mul_one]; norm_num : 1 < ‖lam‖) 1 ht)
          (tendsto_qPochhammerInf_inv_cobounded
            (by rw [norm_mul, Complex.norm_I, mul_one]; norm_num : 1 < ‖lam‖) 1)
          (by norm_num : (2 : ℂ) ≠ 0)).2 =
        (qExpSecond_inv_eq_qPochhammerInf
          (by rw [norm_mul, Complex.norm_I, mul_one]; norm_num : 1 < ‖lam‖) 1 2).symm) ∧
      ((unique_sol_proportional_eq_second
          (by rw [norm_mul, Complex.norm_I, mul_one]; norm_num : 1 < ‖lam‖) 1 g
          (fun t ht ↦ inv_qPochhammerInf_satisfies_proportional_eq_second
            (by rw [norm_mul, Complex.norm_I, mul_one]; norm_num : 1 < ‖lam‖) ht)
          (tendsto_inv_qPochhammerInf_cobounded
            (by rw [norm_mul, Complex.norm_I, mul_one]; norm_num : 1 < ‖lam‖) 1)
          (by norm_num : ‖(1 : ℂ)‖ < ‖(2 : ℂ)‖)).2 =
        (qExpFirst_inv_eq_inv_qPochhammerInf
          (by rw [norm_mul, Complex.norm_I, mul_one]; norm_num : 1 < ‖lam‖)
          (by norm_num : ‖(1 : ℂ)‖ < ‖(2 : ℂ)‖)).symm) := by
  have hlam : 1 < ‖(2 * Complex.I : ℂ)‖ := by
    rw [norm_mul, Complex.norm_I, mul_one]
    norm_num
  have hq : ‖(2 * Complex.I : ℂ)⁻¹‖ < 1 := by
    rw [norm_inv, norm_mul, Complex.norm_I, mul_one]
    norm_num
  have hne : TauCeti.qPochhammerInf (1 / 2 : ℂ) (2 * Complex.I)⁻¹ ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  refine ⟨⟨(qExpSecond_inv_eq_qPochhammerInf hlam 1 2).symm, hne⟩,
    ⟨(qExpFirst_inv_eq_inv_qPochhammerInf hlam (by norm_num)).symm, inv_ne_zero hne⟩,
    rfl, rfl⟩

/-- Real benchmark witness for iterated $\lambda$-derivatives and $\lambda$-integrals of
$(ax; \lambda)_\infty^{\pm 1}$ at $\lambda = 1/2$, $a = 1$, $x = 1/8$, and $n = 2$. -/
theorem qPochhammerInf_iterate_witness_real :
    (lambdaDeriv (1 / 2 : ℝ))^[2] (fun t ↦ TauCeti.qPochhammerInf (1 * t) (1 / 2)) (1 / 8) =
      TauCeti.qPochhammerInf (1 / 8 : ℝ) (1 / 2) / ((1 / 2 : ℝ) * (1 / 64) * (105 / 128)) ∧
    (lambdaIntegral (1 / 2 : ℝ))^[2] (fun t ↦ (TauCeti.qPochhammerInf (1 * t) (1 / 2))⁻¹) (1 / 8) =
      (1 / 64 : ℝ) / ((1 / 8 : ℝ) * (3 / 8) * TauCeti.qPochhammerInf (1 / 8 : ℝ) (1 / 2)) := by
  have hlam : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hax : ‖(1 : ℝ) * (1 / 8)‖ < 1 := by norm_num
  have hqP1 : TauCeti.qPochhammer (1 / 8 : ℝ) (1 / 2) 2 = 105 / 128 := by
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]
    norm_num
  have hqP2 : TauCeti.qPochhammer ((1 / 2 : ℝ)⁻¹ * 1 * (1 / 8)) (1 / 2)⁻¹ 2 = 3 / 8 := by
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]
    norm_num
  have hInf : TauCeti.qPochhammerInf ((1 : ℝ) * (1 / 8)) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hlam hax
  refine ⟨?_, ?_⟩
  · rw [iterate_lambdaDeriv_qPochhammerInf_of_norm_lt_one hlam (by norm_num) 1 2 (by norm_num) hax,
      one_mul, hqP1]
    norm_num [Nat.choose_self]
  · rw [iterate_lambdaIntegral_inv_qPochhammerInf hlam (by norm_num) 1 2 (1 / 8)
      (by rw [hqP2]; norm_num) hInf, one_mul, hqP2]
    norm_num

/-- Complex benchmark witness for iterated $\lambda$-derivatives and $\lambda$-integrals of
$(ax; \lambda)_\infty^{\pm 1}$ at $\lambda = \mathrm{i}/2$, $a = 1$, $x = 1/2$, and $n = 1$. -/
theorem qPochhammerInf_iterate_witness_complex :
    let lam : ℂ := Complex.I / 2
    (lambdaDeriv lam)^[1] (fun t ↦ (TauCeti.qPochhammerInf (1 * t) lam)⁻¹) (1 / 2) =
      (1 / 2 : ℂ) / ((1 / 2 : ℂ) * TauCeti.qPochhammerInf (1 / 2 : ℂ) lam) ∧
    (lambdaIntegral lam)^[1] (fun t ↦ TauCeti.qPochhammerInf (1 * t) lam) (1 / 2) =
      ((1 / 2 : ℂ) / lam) * (1 + Complex.I) * TauCeti.qPochhammerInf (1 / 2 : ℂ) lam := by
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hlam : ‖Complex.I / 2‖ < 1 := by
    rw [norm_div, Complex.norm_I, hnorm2]
    norm_num
  have hlam0 : (Complex.I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero
  have hax : ‖(1 : ℂ) * (1 / 2)‖ < 1 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [iterate_lambdaDeriv_inv_qPochhammerInf_of_norm_lt_one hlam hlam0 1 1 (by norm_num) hax,
      one_mul, TauCeti.qPochhammer_one]
    simp
    ring
  · have hch : (1 + 1).choose 2 = 1 := rfl
    rw [iterate_lambdaIntegral_qPochhammerInf hlam hlam0 1 1 (1 / 2),
      one_mul, TauCeti.qPochhammer_one, hch, pow_one]
    congr 1
    field_simp [Complex.I_ne_zero]
    linear_combination -Complex.I_sq

end Witnesses

end Papers.arxiv_2506_22976
