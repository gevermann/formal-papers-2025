module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyup Seong, Juha Park, Juhwan Lee,
   Jungwoo Lee, Jung-Bin Kim, Wonjae Shin, H. Vincent Poor, "Rate-Matching Framework for
   RSMA-Enabled Multibeam LEO Satellite Communications", arXiv:2502.05535 (v1),
   https://arxiv.org/abs/2502.05535v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_05535/README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Papers.arxiv_2502_05535.PhaseExpectations

/-!
# Quadratic-Over-Linear and Second-Order Cone Approximations

This module formalizes the two convex inner-approximation primitives used in the successive convex
approximation (SCA) rate-matching framework for rate-splitting multiple access (RSMA) multibeam
low-Earth-orbit (LEO) satellite communications:

1. **Quadratic-over-linear first-order Taylor lower bound and convexity**: for a complex Hermitian
   matrix `M`, reference precoding vector `p₀`, and nonzero reference denominator `a₀`, the affine
   Taylor surrogate `quadOverLinTaylor M p₀ a₀ p a` satisfies the exact residual identity
   `quadForm M p - a * quadOverLinTaylor M p₀ a₀ p a =`
   `quadForm M (p - ((a / a₀ : ℝ) : ℂ) • p₀)`.
   When `M` is positive semidefinite and `0 < a₀`, this yields the fractional lower bound
   `quadOverLinTaylor M p₀ a₀ p a ≤ quadForm M p / a` for `a > 0`, the cleared-denominator bound
   `a * denom ≤ quadForm M p` valid for all `a ≥ 0` (including `a = 0`), global convexity
   `ConvexOn ℝ Set.univ (quadForm M)`, and joint convexity `convexOn_quadOverLin` of
   `(p, a) ↦ quadForm M p / a` on `{q : EuclideanSpace ℂ ι × ℝ | 0 < q.2}`.
2. **Second-order cone (SOC) logarithmic inner approximation**: for reference SINR parameter
   `a₀ ≥ 0`, the Lorentz-cone condition `IsSOCRateBound a₀ a rateLn2` is characterized via
   membership in `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`, shown equivalent to
   `0 ≤ a + socV a₀ - rateLn2 ∧ socU a₀ ≤ a * (socV a₀ - rateLn2)`, shown to enforce strict
   positivity `0 < a` whenever `0 < a₀`, proved to imply `rateLn2 ≤ Real.log (1 + a)` for all
   `a₀, a ≥ 0` (including `a₀ = 0` and `a = 0`), shown exact at `(a, rateLn2) = (a₀, log (1 + a₀))`,
   and proved to define a convex subset of `ℝ × ℝ`.

## Main declarations

* `Papers.arxiv_2502_05535.quadOverLinTaylor`,
  `Papers.arxiv_2502_05535.quadOverLinTaylor_def`,
  `Papers.arxiv_2502_05535.quadOverLinTaylor_self`: first-order Taylor minorant of the
  quadratic-over-linear SINR function and its value at the expansion point.
* `Papers.arxiv_2502_05535.quadForm_sub_mul_quadOverLinTaylor`,
  `Papers.arxiv_2502_05535.quadOverLin_ge_quadOverLinTaylor`,
  `Papers.arxiv_2502_05535.quadForm_ge_mul_of_quadOverLinTaylor_ge`,
  `Papers.arxiv_2502_05535.le_quadForm_div_of_quadOverLinTaylor_ge`,
  `Papers.arxiv_2502_05535.convexOn_quadForm`,
  `Papers.arxiv_2502_05535.convexOn_quadOverLin`: exact residual identity, fractional and
  cleared-denominator lower bounds (including at `a = 0`), and convexity of Hermitian
  positive-semidefinite quadratic forms and quadratic-over-linear functions.
* `Papers.arxiv_2502_05535.socV`, `Papers.arxiv_2502_05535.socV_def`,
  `Papers.arxiv_2502_05535.socV_zero`, `Papers.arxiv_2502_05535.socU`,
  `Papers.arxiv_2502_05535.socU_def`, `Papers.arxiv_2502_05535.socU_zero`,
  `Papers.arxiv_2502_05535.IsSOCRateBound`, `Papers.arxiv_2502_05535.isSOCRateBound_def`,
  `Papers.arxiv_2502_05535.mem_secondOrderCone_iff_isSOCRateBound`: SOC logarithmic approximation
  parameters, predicate, and equivalence with membership in
  `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`.
* `Papers.arxiv_2502_05535.isSOCRateBound_iff_mul_ge`,
  `Papers.arxiv_2502_05535.pos_of_isSOCRateBound`,
  `Papers.arxiv_2502_05535.log_ge_of_isSOCRateBound`,
  `Papers.arxiv_2502_05535.isSOCRateBound_tangent_le`,
  `Papers.arxiv_2502_05535.isSOCRateBound_at_ref_iff`,
  `Papers.arxiv_2502_05535.isSOCRateBound_self`,
  `Papers.arxiv_2502_05535.convex_isSOCRateBound_set`: algebraic equivalence, strict positivity
  of `a` for `a₀ > 0`, logarithmic rate lower bound and tangent upper bound, exactness at the
  expansion point, and convexity of the SOC rate-bound feasible set.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2502.05535v1`, Section III,
`\subsection{Proposed RSMA-Based Rate-Matching Framework}`, lines 750–834):

* Eqs. (24)–(28): `quadOverLinTaylor`, `quadOverLinTaylor_def`,
  `quadOverLinTaylor_self`, `quadForm_sub_mul_quadOverLinTaylor`,
  `quadOverLin_ge_quadOverLinTaylor`,
  `quadForm_ge_mul_of_quadOverLinTaylor_ge`, `le_quadForm_div_of_quadOverLinTaylor_ge`,
  `convexOn_quadForm`, `convexOn_quadOverLin`.
* Eqs. (29)–(30): `socV`, `socU`, `IsSOCRateBound`,
  `isSOCRateBound_def`, `mem_secondOrderCone_iff_isSOCRateBound`, `isSOCRateBound_iff_mul_ge`,
  `pos_of_isSOCRateBound`, `log_ge_of_isSOCRateBound`, `isSOCRateBound_tangent_le`,
  `isSOCRateBound_at_ref_iff`, `isSOCRateBound_self`, `convex_isSOCRateBound_set`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder ComplexConjugate

namespace Papers.arxiv_2502_05535

/-! ### Quadratic-over-linear Taylor lower bound and quadratic-form convexity -/

/-- First-order Taylor minorant of the quadratic-over-linear function `quadForm M p / a` around
`(p₀, a₀)`, defined as
`2 * (star p₀.ofLp ⬝ᵥ M.mulVec p.ofLp).re / a₀ - quadForm M p₀ / a₀ ^ 2 * a`. -/
noncomputable def quadOverLinTaylor {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (p₀ : EuclideanSpace ℂ ι) (a₀ : ℝ) (p : EuclideanSpace ℂ ι) (a : ℝ) : ℝ :=
  2 * (star p₀.ofLp ⬝ᵥ M.mulVec p.ofLp).re / a₀ - quadForm M p₀ / a₀ ^ 2 * a

/-- Definitional unfolding lemma for `quadOverLinTaylor`. -/
theorem quadOverLinTaylor_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (p₀ : EuclideanSpace ℂ ι) (a₀ : ℝ) (p : EuclideanSpace ℂ ι) (a : ℝ) :
    quadOverLinTaylor M p₀ a₀ p a =
      2 * (star p₀.ofLp ⬝ᵥ M.mulVec p.ofLp).re / a₀ - quadForm M p₀ / a₀ ^ 2 * a :=
  rfl

/-- At the expansion point `(p₀, a₀)` with `a₀ ≠ 0`, `quadOverLinTaylor` agrees with the
quadratic-over-linear value `quadForm M p₀ / a₀`. -/
@[simp]
theorem quadOverLinTaylor_self {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (p₀ : EuclideanSpace ℂ ι) {a₀ : ℝ} (ha₀ : a₀ ≠ 0) :
    quadOverLinTaylor M p₀ a₀ p₀ a₀ = quadForm M p₀ / a₀ := by
  rw [quadOverLinTaylor_def, quadForm_def]
  field_simp
  ring

private lemma quadForm_nonneg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.PosSemidef) (p : EuclideanSpace ℂ ι) :
    0 ≤ quadForm M p :=
  hM.re_dotProduct_nonneg p.ofLp

private lemma re_dotProduct_mulVec_comm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (u v : EuclideanSpace ℂ ι) :
    (star u.ofLp ⬝ᵥ M.mulVec v.ofLp).re = (star v.ofLp ⬝ᵥ M.mulVec u.ofLp).re := by
  have hconj : star (star v.ofLp ⬝ᵥ M.mulVec u.ofLp) = star u.ofLp ⬝ᵥ M.mulVec v.ofLp := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul',
      star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : star (M j i) = M i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun₂ hM i j
    rw [hij]
    ring
  simpa using congrArg Complex.re hconj.symm

private lemma quadForm_real_linear_comb {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (c d : ℝ) (u v : EuclideanSpace ℂ ι) :
    quadForm M (c • u + d • v) =
      c ^ 2 * quadForm M u + 2 * c * d * (star u.ofLp ⬝ᵥ M.mulVec v.ofLp).re +
        d ^ 2 * quadForm M v := by
  rw [quadForm_def, quadForm_def, quadForm_def]
  have hvec : (c • u + d • v).ofLp = (c : ℂ) • u.ofLp + (d : ℂ) • v.ofLp := by
    ext i
    simp [Complex.real_smul]
  have hstar : star (c • u + d • v).ofLp = (c : ℂ) • star u.ofLp + (d : ℂ) • star v.ofLp := by
    rw [hvec, star_add, star_smul, star_smul]
    simp only [Complex.star_def, Complex.conj_ofReal]
  have hmul :
      M.mulVec (c • u + d • v).ofLp = (c : ℂ) • M.mulVec u.ofLp + (d : ℂ) • M.mulVec v.ofLp := by
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  rw [hstar, hmul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
    smul_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, dotProduct_smul]
  simp only [Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
  rw [re_dotProduct_mulVec_comm hM v u]
  ring

/-- Exact residual identity between `quadForm M p` and `a * quadOverLinTaylor M p₀ a₀ p a` for a
Hermitian matrix `M` and nonzero `a₀`. -/
theorem quadForm_sub_mul_quadOverLinTaylor {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (p₀ : EuclideanSpace ℂ ι) {a₀ : ℝ} (ha₀ : a₀ ≠ 0)
    (p : EuclideanSpace ℂ ι) (a : ℝ) :
    quadForm M p - a * quadOverLinTaylor M p₀ a₀ p a =
      quadForm M (p - ((a / a₀ : ℝ) : ℂ) • p₀) := by
  have hp : p - ((a / a₀ : ℝ) : ℂ) • p₀ = (1 : ℝ) • p + (-(a / a₀)) • p₀ := by
    ext i
    simp [Complex.real_smul, sub_eq_add_neg]
  rw [hp, quadForm_real_linear_comb hM 1 (-(a / a₀)) p p₀, quadOverLinTaylor_def,
    re_dotProduct_mulVec_comm hM p p₀]
  field_simp
  ring

/-- Fractional quadratic-over-linear lower bound: for a positive semidefinite matrix `M`, `0 < a₀`,
and `0 < a`, `quadOverLinTaylor M p₀ a₀ p a ≤ quadForm M p / a`. -/
theorem quadOverLin_ge_quadOverLinTaylor {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.PosSemidef) (p₀ : EuclideanSpace ℂ ι) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (p : EuclideanSpace ℂ ι) {a : ℝ} (ha : 0 < a) :
    quadOverLinTaylor M p₀ a₀ p a ≤ quadForm M p / a := by
  rw [le_div_iff₀' ha, ← sub_nonneg,
    quadForm_sub_mul_quadOverLinTaylor hM.isHermitian p₀ ha₀.ne' p a]
  exact quadForm_nonneg hM _

/-- Ratio lower bound from the quadratic-over-linear Taylor minorant: for a positive semidefinite
matrix `M`, `0 < a₀`, `0 ≤ a`, and `0 < denom`, `denom ≤ quadOverLinTaylor M p₀ a₀ p a` implies
`a ≤ quadForm M p / denom` (valid even when `a = 0`). -/
theorem le_quadForm_div_of_quadOverLinTaylor_ge {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.PosSemidef) {p₀ : EuclideanSpace ℂ ι} {a₀ : ℝ} (ha₀ : 0 < a₀)
    {p : EuclideanSpace ℂ ι} {a denom : ℝ} (ha : 0 ≤ a) (hdenom : 0 < denom)
    (hle : denom ≤ quadOverLinTaylor M p₀ a₀ p a) :
    a ≤ quadForm M p / denom := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · exact div_nonneg (quadForm_nonneg hM p) hdenom.le
  · rw [le_div_iff₀ hdenom]
    calc
      a * denom ≤ a * quadOverLinTaylor M p₀ a₀ p a :=
        mul_le_mul_of_nonneg_left hle ha
      _ ≤ a * (quadForm M p / a) :=
        mul_le_mul_of_nonneg_left (quadOverLin_ge_quadOverLinTaylor hM p₀ ha₀ p ha_pos) ha
      _ = quadForm M p := mul_div_cancel₀ _ ha_pos.ne'

/-- Cleared-denominator lower bound from the quadratic-over-linear Taylor minorant: for a positive
semidefinite matrix `M`, `0 < a₀`, `0 ≤ a`, and `0 < denom`,
`denom ≤ quadOverLinTaylor M p₀ a₀ p a` implies `a * denom ≤ quadForm M p` (valid even when
`a = 0`). -/
theorem quadForm_ge_mul_of_quadOverLinTaylor_ge {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.PosSemidef) {p₀ : EuclideanSpace ℂ ι} {a₀ : ℝ} (ha₀ : 0 < a₀)
    {p : EuclideanSpace ℂ ι} {a denom : ℝ} (ha : 0 ≤ a) (hdenom : 0 < denom)
    (hle : denom ≤ quadOverLinTaylor M p₀ a₀ p a) :
    a * denom ≤ quadForm M p :=
  (le_div_iff₀ hdenom).mp (le_quadForm_div_of_quadOverLinTaylor_ge hM ha₀ ha hdenom hle)

/-- Global convexity of the real quadratic form `quadForm M` on `EuclideanSpace ℂ ι` for every
positive semidefinite matrix `M`. -/
theorem convexOn_quadForm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    ConvexOn ℝ Set.univ (quadForm M) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hdiff : quadForm M ((1 : ℝ) • x + (-1 : ℝ) • y) =
      quadForm M x - 2 * (star x.ofLp ⬝ᵥ M.mulVec y.ofLp).re + quadForm M y := by
    rw [quadForm_real_linear_comb hM.isHermitian 1 (-1) x y]
    ring
  have hcross : 2 * (star x.ofLp ⬝ᵥ M.mulVec y.ofLp).re ≤ quadForm M x + quadForm M y := by
    linarith [quadForm_nonneg hM ((1 : ℝ) • x + (-1 : ℝ) • y)]
  have hmul :
      a * b * (2 * (star x.ofLp ⬝ᵥ M.mulVec y.ofLp).re) ≤
        a * b * (quadForm M x + quadForm M y) :=
    mul_le_mul_of_nonneg_left hcross (mul_nonneg ha hb)
  rw [quadForm_real_linear_comb hM.isHermitian a b x y, smul_eq_mul, smul_eq_mul]
  have ha_sq : a ^ 2 + a * b = a := by nlinarith
  have hb_sq : b ^ 2 + a * b = b := by nlinarith
  calc
    a ^ 2 * quadForm M x + 2 * a * b * (star x.ofLp ⬝ᵥ M.mulVec y.ofLp).re +
        b ^ 2 * quadForm M y
      = a ^ 2 * quadForm M x + a * b * (2 * (star x.ofLp ⬝ᵥ M.mulVec y.ofLp).re) +
          b ^ 2 * quadForm M y := by ring
    _ ≤ a ^ 2 * quadForm M x + a * b * (quadForm M x + quadForm M y) +
          b ^ 2 * quadForm M y := by gcongr
    _ = (a ^ 2 + a * b) * quadForm M x + (b ^ 2 + a * b) * quadForm M y := by ring
    _ = a * quadForm M x + b * quadForm M y := by rw [ha_sq, hb_sq]

/-- Global convexity of the quadratic-over-linear function `(p, a) ↦ quadForm M p / a` on the
open upper half-space `{q : EuclideanSpace ℂ ι × ℝ | 0 < q.2}` for any positive semidefinite
matrix `M`. -/
theorem convexOn_quadOverLin {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    ConvexOn ℝ {q : EuclideanSpace ℂ ι × ℝ | 0 < q.2} (fun q ↦ quadForm M q.1 / q.2) := by
  refine ⟨?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)
  · simp only [Set.mem_ofPred_eq] at hx hy
    set p₀ : EuclideanSpace ℂ ι := a • x.1 + b • y.1
    set a₀ : ℝ := a * x.2 + b * y.2
    have ha₀ : 0 < a₀ := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        simpa [a₀] using hy
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)
    have hx_le : quadOverLinTaylor M p₀ a₀ x.1 x.2 ≤ quadForm M x.1 / x.2 :=
      quadOverLin_ge_quadOverLinTaylor hM p₀ ha₀ x.1 hx
    have hy_le : quadOverLinTaylor M p₀ a₀ y.1 y.2 ≤ quadForm M y.1 / y.2 :=
      quadOverLin_ge_quadOverLinTaylor hM p₀ ha₀ y.1 hy
    have hlin :
        a * quadOverLinTaylor M p₀ a₀ x.1 x.2 + b * quadOverLinTaylor M p₀ a₀ y.1 y.2 =
          quadOverLinTaylor M p₀ a₀ p₀ a₀ := by
      simp only [quadOverLinTaylor_def, p₀, a₀]
      have hp : (a • x.1 + b • y.1).ofLp = (a : ℂ) • x.1.ofLp + (b : ℂ) • y.1.ofLp := by
        ext i
        simp [Complex.real_smul]
      rw [hp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
        dotProduct_smul, dotProduct_smul, Complex.add_re, smul_eq_mul, smul_eq_mul,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      ring
    have hcomb :
        quadOverLinTaylor M p₀ a₀ p₀ a₀ ≤
          a * (quadForm M x.1 / x.2) + b * (quadForm M y.1 / y.2) := by
      rw [← hlin]
      exact add_le_add (mul_le_mul_of_nonneg_left hx_le ha) (mul_le_mul_of_nonneg_left hy_le hb)
    rw [quadOverLinTaylor_self M p₀ ha₀.ne'] at hcomb
    simpa only [p₀, a₀, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      using hcomb

/-! ### Second-order cone (SOC) logarithmic inner approximation -/

/-- Auxiliary scalar offset `socV a₀ = Real.log (1 + a₀) + a₀ / (1 + a₀)` in the second-order cone
logarithmic rate inner approximation. -/
noncomputable def socV (a₀ : ℝ) : ℝ :=
  Real.log (1 + a₀) + a₀ / (1 + a₀)

/-- Definitional unfolding lemma for `socV`. -/
theorem socV_def (a₀ : ℝ) : socV a₀ = Real.log (1 + a₀) + a₀ / (1 + a₀) :=
  rfl

/-- At `a₀ = 0`, `socV 0` vanishes. -/
@[simp, grind =]
theorem socV_zero : socV 0 = 0 := by
  simp [socV_def]

/-- Auxiliary quadratic-over-linear parameter `socU a₀ = a₀ ^ 2 / (1 + a₀)` in the second-order cone
logarithmic rate inner approximation. -/
noncomputable def socU (a₀ : ℝ) : ℝ :=
  a₀ ^ 2 / (1 + a₀)

/-- Definitional unfolding lemma for `socU`. -/
theorem socU_def (a₀ : ℝ) : socU a₀ = a₀ ^ 2 / (1 + a₀) :=
  rfl

/-- At `a₀ = 0`, `socU 0` vanishes. -/
@[simp, grind =]
theorem socU_zero : socU 0 = 0 := by
  simp [socU_def]

/-- Second-order cone inner approximation of the logarithmic rate constraint
`rateLn2 ≤ Real.log (1 + a)` around reference parameter `a₀`. -/
noncomputable def IsSOCRateBound (a₀ a rateLn2 : ℝ) : Prop :=
  ‖WithLp.toLp 2 (![2 * Real.sqrt (socU a₀), a - socV a₀ + rateLn2] : Fin 2 → ℝ)‖ ≤
    a + socV a₀ - rateLn2

/-- Definitional unfolding lemma for `IsSOCRateBound`. -/
theorem isSOCRateBound_def (a₀ a rateLn2 : ℝ) :
    IsSOCRateBound a₀ a rateLn2 =
      (‖WithLp.toLp 2 (![2 * Real.sqrt (socU a₀), a - socV a₀ + rateLn2] : Fin 2 → ℝ)‖ ≤
        a + socV a₀ - rateLn2) :=
  rfl

/-- Membership in `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))` characterizes
`IsSOCRateBound a₀ a rateLn2`. -/
theorem mem_secondOrderCone_iff_isSOCRateBound (a₀ a rateLn2 : ℝ) :
    WithLp.toLp 2
        (a + socV a₀ - rateLn2,
          WithLp.toLp 2 (![2 * Real.sqrt (socU a₀), a - socV a₀ + rateLn2] : Fin 2 → ℝ)) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
    IsSOCRateBound a₀ a rateLn2 :=
  .rfl

/-- Algebraic equivalence between the second-order cone condition `IsSOCRateBound a₀ a rateLn2` and
the rotated-cone / hyperbolic inequalities `0 ≤ a + socV a₀ - rateLn2` and
`socU a₀ ≤ a * (socV a₀ - rateLn2)` for `0 ≤ a₀` and `0 ≤ a`. -/
theorem isSOCRateBound_iff_mul_ge {a₀ a rateLn2 : ℝ} (ha₀ : 0 ≤ a₀) (ha : 0 ≤ a) :
    IsSOCRateBound a₀ a rateLn2 ↔
      0 ≤ a + socV a₀ - rateLn2 ∧ socU a₀ ≤ a * (socV a₀ - rateLn2) := by
  have hu : 0 ≤ socU a₀ := by
    rw [socU_def]
    positivity
  have hrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
  let z : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
    WithLp.toLp 2 (WithLp.toLp 2 (a / √2, (socV a₀ - rateLn2) / √2), Real.sqrt (socU a₀))
  have hsoc_iff :
      ProperCone.rotatedSecondOrderEquiv ℝ z ∈
          ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) ↔
        IsSOCRateBound a₀ a rateLn2 := by
    rw [ProperCone.mem_secondOrderCone_iff, isSOCRateBound_def]
    have hfst :
        (ProperCone.rotatedSecondOrderEquiv ℝ z).fst = (a + socV a₀ - rateLn2) / 2 := by
      simp only [z, ProperCone.rotatedSecondOrderEquiv_fst, WithLp.toLp_fst, WithLp.toLp_snd]
      rw [← add_div, div_div, hsq2]
      ring
    have hsnd_sq :
        ‖(ProperCone.rotatedSecondOrderEquiv ℝ z).snd‖ ^ 2 =
          (‖WithLp.toLp 2
              (![2 * Real.sqrt (socU a₀), a - socV a₀ + rateLn2] : Fin 2 → ℝ)‖ / 2) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, div_pow, PiLp.norm_sq_eq_of_L2]
      simp only [z, ProperCone.rotatedSecondOrderEquiv_snd_fst,
        ProperCone.rotatedSecondOrderEquiv_snd_snd, WithLp.toLp_fst, WithLp.toLp_snd,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, sq_abs]
      rw [← sub_div, div_div, hsq2, mul_pow, Real.sq_sqrt hu]
      ring
    have hsnd :
        ‖(ProperCone.rotatedSecondOrderEquiv ℝ z).snd‖ =
          ‖WithLp.toLp 2 (![2 * Real.sqrt (socU a₀), a - socV a₀ + rateLn2] : Fin 2 → ℝ)‖ / 2 :=
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsnd_sq
    rw [hfst, hsnd]
    constructor <;> intro h <;> linarith
  rw [← hsoc_iff, ProperCone.rotatedSecondOrderEquiv_mem_secondOrderCone_iff,
    ProperCone.mem_rotatedSecondOrderCone_iff]
  simp only [z, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hu]
  have hrot :
      (0 ≤ a / √2 ∧ 0 ≤ (socV a₀ - rateLn2) / √2 ∧
          socU a₀ ≤ 2 * (a / √2) * ((socV a₀ - rateLn2) / √2)) ↔
        (0 ≤ socV a₀ - rateLn2 ∧ socU a₀ ≤ a * (socV a₀ - rateLn2)) := by
    have ha_div : 0 ≤ a / √2 := div_nonneg ha hrt2.le
    have hv_iff : 0 ≤ (socV a₀ - rateLn2) / √2 ↔ 0 ≤ socV a₀ - rateLn2 :=
      ⟨fun h ↦ by simpa only [div_mul_cancel₀ _ hrt2.ne'] using mul_nonneg h hrt2.le,
        fun h ↦ div_nonneg h hrt2.le⟩
    have hmul_eq : 2 * (a / √2) * ((socV a₀ - rateLn2) / √2) = a * (socV a₀ - rateLn2) := by
      calc
        2 * (a / √2) * ((socV a₀ - rateLn2) / √2) =
            2 * (a * (socV a₀ - rateLn2)) / (√2 * √2) := by ring
        _ = 2 * (a * (socV a₀ - rateLn2)) / 2 := by rw [hsq2]
        _ = a * (socV a₀ - rateLn2) := by ring
    rw [hv_iff, hmul_eq]
    exact ⟨fun ⟨_, hv, hm⟩ ↦ ⟨hv, hm⟩, fun ⟨hv, hm⟩ ↦ ⟨ha_div, hv, hm⟩⟩
  rw [hrot]
  refine ⟨fun ⟨hv, hm⟩ ↦ ⟨?_, hm⟩, fun ⟨hsum, hm⟩ ↦ ⟨?_, hm⟩⟩
  · rw [add_sub_assoc]
    exact add_nonneg ha hv
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · linarith
    · by_contra! hneg
      have hlt : a * (socV a₀ - rateLn2) < 0 := mul_neg_of_pos_of_neg ha_pos hneg
      linarith

/-- Strict positivity of `a` enforced by `IsSOCRateBound a₀ a rateLn2` whenever `0 < a₀` and
`0 ≤ a`. -/
theorem pos_of_isSOCRateBound {a₀ a rateLn2 : ℝ} (ha₀ : 0 < a₀) (ha : 0 ≤ a)
    (hsoc : IsSOCRateBound a₀ a rateLn2) :
    0 < a := by
  have hmul : socU a₀ ≤ a * (socV a₀ - rateLn2) :=
    ((isSOCRateBound_iff_mul_ge ha₀.le ha).mp hsoc).2
  have hu_pos : 0 < socU a₀ := by
    rw [socU_def]
    positivity
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_mul] at hmul
    linarith
  · exact ha_pos

/-- Soundness of the second-order cone inner approximation: for all `0 ≤ a₀`, `0 ≤ a`, and
`rateLn2 : ℝ` (including at `a₀ = 0` or `a = 0`), `IsSOCRateBound a₀ a rateLn2` implies
`rateLn2 ≤ Real.log (1 + a)`. -/
theorem log_ge_of_isSOCRateBound {a₀ a rateLn2 : ℝ} (ha₀ : 0 ≤ a₀) (ha : 0 ≤ a)
    (hsoc : IsSOCRateBound a₀ a rateLn2) :
    rateLn2 ≤ Real.log (1 + a) := by
  obtain ⟨hnonneg, hmul⟩ := (isSOCRateBound_iff_mul_ge ha₀ ha).mp hsoc
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_mul, socU_def] at hmul
    have h1a₀ : 0 < 1 + a₀ := by linarith
    have ha₀_sq : a₀ ^ 2 ≤ 0 := by
      by_contra! hpos
      have : 0 < a₀ ^ 2 / (1 + a₀) := div_pos hpos h1a₀
      linarith
    have ha₀_eq : a₀ = 0 := sq_eq_zero_iff.mp (le_antisymm ha₀_sq (sq_nonneg a₀))
    subst ha₀_eq
    simpa [socV_zero] using hnonneg
  · have h1a₀ : 0 < 1 + a₀ := by linarith
    have h1a : 0 < 1 + a := by linarith
    have hlog : Real.log (1 + a₀) - Real.log (1 + a) ≤ (1 + a₀) / (1 + a) - 1 := by
      rw [← Real.log_div h1a₀.ne' h1a.ne']
      exact Real.log_le_sub_one_of_pos (div_pos h1a₀ h1a)
    have hdiff_nonneg : 0 ≤ (a₀ - a) ^ 2 / ((1 + a₀) * a * (1 + a)) := by
      positivity
    have halg : (1 + a₀) / (1 + a) - 1 ≤ a₀ ^ 2 / ((1 + a₀) * a) - a₀ / (1 + a₀) := by
      have hid :
          a₀ ^ 2 / ((1 + a₀) * a) - a₀ / (1 + a₀) - ((1 + a₀) / (1 + a) - 1) =
            (a₀ - a) ^ 2 / ((1 + a₀) * a * (1 + a)) := by
        field_simp
        ring
      linarith
    have hrate_div : rateLn2 ≤ socV a₀ - socU a₀ / a := by
      have hdiv : socU a₀ / a ≤ socV a₀ - rateLn2 := (div_le_iff₀' ha_pos).mpr hmul
      linarith
    rw [socV_def, socU_def, div_div] at hrate_div
    linarith

/-- Exactness of the second-order cone inner approximation at the reference point `a = a₀` with
`rateLn2 = Real.log (1 + a₀)` for all `0 ≤ a₀`. -/
theorem isSOCRateBound_self {a₀ : ℝ} (ha₀ : 0 ≤ a₀) :
    IsSOCRateBound a₀ a₀ (Real.log (1 + a₀)) := by
  rw [isSOCRateBound_iff_mul_ge ha₀ ha₀]
  refine ⟨?_, ?_⟩
  · rw [socV_def]
    have h1a₀ : 0 ≤ a₀ / (1 + a₀) := by positivity
    linarith
  · rw [socU_def, socV_def]
    have hid :
        a₀ ^ 2 / (1 + a₀) = a₀ * (Real.log (1 + a₀) + a₀ / (1 + a₀) - Real.log (1 + a₀)) := by
      ring
    exact hid.le

/-- Tangent-hyperplane rate upper bound implied by `IsSOCRateBound a₀ a rateLn2` for `0 ≤ a₀` and
`0 ≤ a`: `rateLn2 ≤ Real.log (1 + a₀) + (a - a₀) / (1 + a₀)`. -/
theorem isSOCRateBound_tangent_le {a₀ a rateLn2 : ℝ} (ha₀ : 0 ≤ a₀) (ha : 0 ≤ a)
    (hsoc : IsSOCRateBound a₀ a rateLn2) :
    rateLn2 ≤ Real.log (1 + a₀) + (a - a₀) / (1 + a₀) := by
  have hlog : rateLn2 ≤ Real.log (1 + a) := log_ge_of_isSOCRateBound ha₀ ha hsoc
  have h1a₀ : 0 < 1 + a₀ := by linarith
  have h1a : 0 < 1 + a := by linarith
  have hconc : Real.log (1 + a) - Real.log (1 + a₀) ≤ (a - a₀) / (1 + a₀) := by
    rw [← Real.log_div h1a.ne' h1a₀.ne']
    have hsub := Real.log_le_sub_one_of_pos (div_pos h1a h1a₀)
    have hid : (1 + a) / (1 + a₀) - 1 = (a - a₀) / (1 + a₀) := by
      field_simp
      ring
    linarith
  linarith

/-- At the expansion point `a = a₀` with `0 < a₀`, `IsSOCRateBound a₀ a₀ rateLn2` holds if and
only if `rateLn2 ≤ Real.log (1 + a₀)`. -/
theorem isSOCRateBound_at_ref_iff {a₀ rateLn2 : ℝ} (ha₀ : 0 < a₀) :
    IsSOCRateBound a₀ a₀ rateLn2 ↔ rateLn2 ≤ Real.log (1 + a₀) := by
  refine ⟨fun h ↦ log_ge_of_isSOCRateBound ha₀.le ha₀.le h, fun hrate ↦ ?_⟩
  rw [isSOCRateBound_iff_mul_ge ha₀.le ha₀.le]
  refine ⟨?_, ?_⟩
  · rw [socV_def]
    have hdiv : 0 ≤ a₀ / (1 + a₀) := by positivity
    linarith
  · rw [socU_def, socV_def]
    have hsub : 0 ≤ Real.log (1 + a₀) - rateLn2 := sub_nonneg.mpr hrate
    have hmul : a₀ * 0 ≤ a₀ * (Real.log (1 + a₀) - rateLn2) :=
      mul_le_mul_of_nonneg_left hsub ha₀.le
    calc
      a₀ ^ 2 / (1 + a₀) = a₀ * (a₀ / (1 + a₀)) := by ring
      _ ≤ a₀ * (Real.log (1 + a₀) - rateLn2 + a₀ / (1 + a₀)) := by linarith
      _ = a₀ * (Real.log (1 + a₀) + a₀ / (1 + a₀) - rateLn2) := by ring

private lemma prodLp_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

/-- Convexity of the second-order cone logarithmic rate-bound feasible set
`{q : ℝ × ℝ | IsSOCRateBound a₀ q.1 q.2}` for every `a₀ : ℝ`. -/
theorem convex_isSOCRateBound_set (a₀ : ℝ) :
    Convex ℝ {q : ℝ × ℝ | IsSOCRateBound a₀ q.1 q.2} := by
  let L : (ℝ × ℝ) →ₗ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun q ↦ WithLp.toLp 2 (q.1 - q.2, WithLp.toLp 2 (![0, q.1 + q.2] : Fin 2 → ℝ))
      map_add' := fun q₁ q₂ ↦ by
        refine prodLp_ext ?_ ?_
        · simp only [WithLp.add_fst, WithLp.toLp_fst, Prod.fst_add, Prod.snd_add]
          ring
        · ext i
          fin_cases i <;>
            simp only [WithLp.add_snd, WithLp.toLp_snd, PiLp.add_apply, Fin.zero_eta,
              Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, Prod.fst_add, Prod.snd_add] <;>
            ring
      map_smul' := fun c q ↦ by
        refine prodLp_ext ?_ ?_
        · simp only [WithLp.smul_fst, WithLp.toLp_fst, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, RingHom.id_apply]
          ring
        · ext i
          fin_cases i <;>
            simp only [WithLp.smul_snd, WithLp.toLp_snd, PiLp.smul_apply, Fin.zero_eta,
              Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
              RingHom.id_apply] <;>
            ring }
  let v₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 (socV a₀, WithLp.toLp 2 (![2 * Real.sqrt (socU a₀), -socV a₀] : Fin 2 → ℝ))
  let T : (ℝ × ℝ) →ᵃ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun q ↦ L q + v₀
      linear := L
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, map_add]
        abel }
  have hT : ∀ q : ℝ × ℝ,
      T q = WithLp.toLp 2
        (q.1 + socV a₀ - q.2,
          WithLp.toLp 2 (![2 * Real.sqrt (socU a₀), q.1 - socV a₀ + q.2] : Fin 2 → ℝ)) := by
    intro q
    refine prodLp_ext ?_ ?_
    · simp only [T, L, v₀, AffineMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.add_fst,
        WithLp.toLp_fst]
      ring
    · ext i
      fin_cases i <;>
        simp only [T, L, v₀, AffineMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.add_snd,
          WithLp.toLp_snd, PiLp.add_apply, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
          Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
        ring
  have hset :
      {q : ℝ × ℝ | IsSOCRateBound a₀ q.1 q.2} =
        T ⁻¹' (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) := by
    ext q
    rw [Set.mem_preimage, SetLike.mem_coe, hT q, mem_secondOrderCone_iff_isSOCRateBound]
    rfl
  rw [hset]
  exact (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))).convex.affine_preimage T

end Papers.arxiv_2502_05535
