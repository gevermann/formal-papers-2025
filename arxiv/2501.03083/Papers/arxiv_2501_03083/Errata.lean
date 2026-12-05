module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Chemin, Jonathan Lambrechts,
   Nicolas Moës, Jean-François Remacle, "Solving the Porous Medium Equation with the eXtreme
   Mesh deformation approach (X-Mesh)", arXiv:2501.03083, https://arxiv.org/abs/2501.03083v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Chemin, Jonathan Lambrechts, Nicolas Moës, and Jean-François Remacle, "Solving the
Porous Medium Equation with the eXtreme Mesh deformation approach (X-Mesh)", arXiv:2501.03083
(2025-01-06), https://arxiv.org/abs/2501.03083v1. Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2501_03083/README.md.
-/

public import Papers.arxiv_2501_03083.BarenblattPattle

/-!
# Source Discrepancy Note for Benchmark Initialization (`eq:valBPsim`, `arXiv:2501.03083v1`)

In Section 4.1 (`manuscript.tex`, line 709),
the initial simulation time for a prescribed Barenblatt–Pattle interface radius $r > 0$ is printed
as
$$t_0 = (k r^2)^{\frac{1}{\alpha m + 2 b}}$$
with the undefined symbol $b$ in place of the spatial spreading exponent
$\beta = \frac{1}{m d + 2}$ defined in Section 2.3 (line 159). Under the scaling relation
$\alpha m + 2 \beta = 1$, replacing $b$ by $\beta$ yields $t_0 = k r^2$ and ensures that the
initial Barenblatt–Pattle front radius satisfies $f(t_0) = r$ for $C = t_0^{\alpha m}$.

## Main declarations

* `bpInitTimePrinted`: the printed expression $(k r^2)^{1 / (\alpha m + 2 b)}$ parameterized by
  an arbitrary real exponent parameter $b$.
* `bpInitTimePrinted_eq_bpInitTime`: agreement with `bpInitTime` when $b = \beta$.
* `bpFrontRadius_bpInitTimePrinted_ne`: proof that for any $d \ge 1$, $m > 0$, $\kappa > 0$,
  $r > 0$ with $k r^2 \ne 1$, and any $b \ne \beta$ with $\alpha m + 2 b \ne 0$, the printed
  formula produces an initial front radius $f(t_0^{\mathrm{printed}}) \ne r$.
* `bpInitTimePrinted_benchmark2D_counterexample`: concrete two-dimensional numerical witness
  ($d = 2$, $m = 2$, $\kappa = 1$, $r = 3 / 20$, $b = 0$) where $t_0^{\mathrm{printed}} =
  (3 / 800)^2 \ne 3 / 800$ and $f(t_0^{\mathrm{printed}}) \ne 3 / 20$.

## Source correspondence

* Section 4.1 (`manuscript.tex`, line 709):
  `bpInitTimePrinted`, `bpInitTimePrinted_eq_bpInitTime`, `bpFrontRadius_bpInitTimePrinted_ne`,
  `bpInitTimePrinted_benchmark2D_counterexample`.

## Formalization Notes

Documents the typographical symbol substitution $b \leftrightarrow \beta$ in `\label{eq:valBPsim}`
(line 709 of `manuscript.tex`); see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_03083

/-- Printed initial simulation time $t_0 = (k r^2)^{1 / (\alpha m + 2 b)}$ from
`\label{eq:valBPsim}` (line 709 of `manuscript.tex`) with an arbitrary parameter $b$, guarded by $0$
outside $m > 0$, $\kappa > 0$, $r > 0$, and $\alpha m + 2 b \ne 0$. -/
def bpInitTimePrinted (d : ℕ) (m κ r b : ℝ) : ℝ :=
  have := Classical.propDecidable (0 < m ∧ 0 < κ ∧ 0 < r ∧ bpAlpha d m * m + 2 * b ≠ 0)
  if 0 < m ∧ 0 < κ ∧ 0 < r ∧ bpAlpha d m * m + 2 * b ≠ 0 then
    (bpKappa d m κ * r ^ 2) ^ (1 / (bpAlpha d m * m + 2 * b))
  else 0

/-- Definitional unfolding of `bpInitTimePrinted`. -/
theorem bpInitTimePrinted_def (d : ℕ) (m κ r b : ℝ) :
    bpInitTimePrinted d m κ r b =
      (have := Classical.propDecidable (0 < m ∧ 0 < κ ∧ 0 < r ∧ bpAlpha d m * m + 2 * b ≠ 0)
      if 0 < m ∧ 0 < κ ∧ 0 < r ∧ bpAlpha d m * m + 2 * b ≠ 0 then
        (bpKappa d m κ * r ^ 2) ^ (1 / (bpAlpha d m * m + 2 * b))
      else 0) := by rfl

/-- Evaluation of `bpInitTimePrinted` in the nondegenerate regime. -/
@[simp, grind =]
theorem bpInitTimePrinted_of_pos (d : ℕ) {m κ r b : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hr : 0 < r)
    (hb : bpAlpha d m * m + 2 * b ≠ 0) :
    bpInitTimePrinted d m κ r b =
      (bpKappa d m κ * r ^ 2) ^ (1 / (bpAlpha d m * m + 2 * b)) := by
  simp [bpInitTimePrinted, hm, hκ, hr, hb]

/-- Setting $b = \beta = \mathrm{bpBeta}\,d\,m$ in `bpInitTimePrinted` recovers the repaired
initial time `bpInitTime d m κ r = k r^2` for all $m > 0$, $\kappa > 0$, and $r > 0$. -/
theorem bpInitTimePrinted_eq_bpInitTime (d : ℕ) {m κ r : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (hr : 0 < r) :
    bpInitTimePrinted d m κ r (bpBeta d m) = bpInitTime d m κ r := by
  have hpart : bpAlpha d m * m + 2 * bpBeta d m = 1 :=
    bpAlpha_mul_add_two_mul_bpBeta_of_pos d hm
  rw [bpInitTimePrinted_of_pos d hm hκ hr (by rw [hpart]; exact one_ne_zero), bpInitTime_def]
  simp [hm, hκ, hr]

/-- Whenever $m > 0$, $\kappa > 0$, $r > 0$ satisfy $k r^2 \ne 1$ and $b \ne \beta$ with
$\alpha m + 2 b \ne 0$, the printed initialization $t_0^{\mathrm{printed}} =
(k r^2)^{1 / (\alpha m + 2 b)}$ and $C^{\mathrm{printed}} = (t_0^{\mathrm{printed}})^{\alpha m}$
violate the intended initial interface radius condition $f(t_0^{\mathrm{printed}}) = r$. -/
theorem bpFrontRadius_bpInitTimePrinted_ne (d : ℕ) {m κ r b : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (hr : 0 < r) (hkr : bpKappa d m κ * r ^ 2 ≠ 1) (hb_ne : b ≠ bpBeta d m)
    (hb_den : bpAlpha d m * m + 2 * b ≠ 0) :
    let t₀ := bpInitTimePrinted d m κ r b
    let C := t₀ ^ (bpAlpha d m * m)
    bpFrontRadius d m κ C t₀ ≠ r := by
  intro t₀ C hEq
  have hk : 0 < bpKappa d m κ := bpKappa_pos d hm hκ
  have hkr_pos : 0 < bpKappa d m κ * r ^ 2 := mul_pos hk (sq_pos_of_pos hr)
  have ht₀_eq : t₀ = (bpKappa d m κ * r ^ 2) ^ (1 / (bpAlpha d m * m + 2 * b)) :=
    bpInitTimePrinted_of_pos d hm hκ hr hb_den
  have ht₀ : 0 < t₀ := by
    rw [ht₀_eq]
    exact Real.rpow_pos_of_pos hkr_pos _
  have hC : 0 < C := Real.rpow_pos_of_pos ht₀ _
  have hFront :
      bpFrontRadius d m κ C t₀ =
        Real.sqrt (t₀ ^ (bpAlpha d m * m) / bpKappa d m κ) * t₀ ^ bpBeta d m := by
    rw [bpFrontRadius_of_pos d hm hκ hC ht₀]
  rw [hFront] at hEq
  have hsq := congrArg (fun z : ℝ ↦ z ^ 2) hEq
  rw [mul_pow, Real.sq_sqrt (div_nonneg (Real.rpow_nonneg ht₀.le _) hk.le),
    div_mul_eq_mul_div, div_eq_iff hk.ne', ← Real.rpow_natCast (t₀ ^ bpBeta d m) 2,
    ← Real.rpow_mul ht₀.le, ← Real.rpow_add ht₀] at hsq
  have hexp_eq : bpAlpha d m * m + bpBeta d m * (2 : ℕ) = 1 := by
    push_cast
    linarith [bpAlpha_mul_add_two_mul_bpBeta_of_pos d hm]
  rw [hexp_eq, Real.rpow_one] at hsq
  have hpow_ne : 1 / (bpAlpha d m * m + 2 * b) ≠ 1 := by
    rw [one_div, inv_ne_one]
    intro h1
    have hpart := bpAlpha_mul_add_two_mul_bpBeta_of_pos d hm
    apply hb_ne
    linarith
  have ht₀_ne : t₀ ≠ bpKappa d m κ * r ^ 2 := by
    rw [ht₀_eq]
    intro hfix
    have hinj := (Real.rpow_right_inj hkr_pos hkr).mp (hfix.trans (Real.rpow_one _).symm)
    exact hpow_ne hinj
  exact ht₀_ne (by linarith)

/-- Concrete two-dimensional counterexample ($d = 2$, $m = 2$, $\kappa = 1$, $r = 3 / 20$, $b = 0$)
showing that the printed formula `bpInitTimePrinted` yields
$t_0^{\mathrm{printed}} = (3 / 800)^{3 / 2} \ne 3 / 800$ and
$f(t_0^{\mathrm{printed}}) \ne 3 / 20$. -/
theorem bpInitTimePrinted_benchmark2D_counterexample :
    let m : ℝ := 2
    let κ : ℝ := 1
    let r : ℝ := 3 / 20
    let b : ℝ := 0
    let t₀ := bpInitTimePrinted 2 m κ r b
    let C := t₀ ^ (bpAlpha 2 m * m)
    t₀ = ((3 : ℝ) / 800) ^ ((3 : ℝ) / 2) ∧ bpFrontRadius 2 m κ C t₀ ≠ 3 / 20 := by
  have hm : (0 : ℝ) < 2 := by norm_num
  have hκ : (0 : ℝ) < 1 := zero_lt_one
  have hr : (0 : ℝ) < 3 / 20 := by norm_num
  have hα : bpAlpha 2 2 = 1 / 3 := by
    rw [bpAlpha_of_nonneg 2 hm.le]; norm_num
  have hβ : bpBeta 2 2 = 1 / 6 := by
    rw [bpBeta_of_nonneg 2 hm.le]; norm_num
  have hk : bpKappa 2 2 1 = 1 / 6 := by
    rw [bpKappa_of_nonneg 2 hm.le hκ.ne']; norm_num
  have hb_den : bpAlpha 2 2 * 2 + 2 * (0 : ℝ) ≠ 0 := by rw [hα]; norm_num
  refine ⟨?_, ?_⟩
  · rw [bpInitTimePrinted_of_pos 2 hm hκ hr hb_den, hα, hk]
    norm_num
  · exact bpFrontRadius_bpInitTimePrinted_ne 2 hm hκ hr
      (by rw [hk]; norm_num) (by rw [hβ]; norm_num) hb_den

end Papers.arxiv_2501_03083
