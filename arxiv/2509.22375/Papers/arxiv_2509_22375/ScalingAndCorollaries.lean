module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Crowley, Iñaki Esnaola, "Symmetry
   of concentration and scaling for self-bounding functions", arXiv:2509.22375,
   https://arxiv.org/abs/2509.22375. Original paper copyright (c) 2025 George Crowley,
   Iñaki Esnaola, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2509_22375.BoucheronComparison
public import «Papers».arxiv_2509_22375.Defs
public import «Papers».arxiv_2509_22375.EntropyAndHarris
public import «Papers».arxiv_2509_22375.ImprovedConcentration
public import «Papers».arxiv_2509_22375.ImprovedParameters
public import «Papers».arxiv_2509_22375.SymmetryConcentration
public import «Papers».arxiv_2509_22375.VariationalSymmetry

/-!
# Classical $(a, b)$ Self-Bounding Corollaries and Scaling Comparison

This module formalizes the classical $(a, b)$ self-bounding concentration inequalities from
Section 2.1 (Theorem 1 and Theorem 2), Remark 3, and the Section 3 scaling comparison
(`\label{section:scaling}`) of Crowley and Esnaola (`arXiv:2509.22375`):

1. **Classical upper-tail bounds for $(a, b)$ self-bounding functions (Theorem 1)**:
   - McDiarmid–Reed (2006) CGF bound $\log \mathbb{E}[e^{\lambda (Z - \mathbb{E}[Z])}] \leq
     \frac{a \mathbb{E}[Z] + b}{2(1 - a \lambda)} \lambda^2$ ($0 \leq \lambda$, $a \lambda < 1$)
     and tail bound $\mathbb{P}(Z - \mathbb{E}[Z] \geq t) \leq
     \exp(-t^2 / (2(a \mathbb{E}[Z] + b + a t)))$.
   - Boucheron–Lugosi–Massart (2009) refined CGF bound with $c_+ = \max((3a - 1)/6, 0)$ and
     tail bound $\mathbb{P}(Z - \mathbb{E}[Z] \geq t) \leq
     \exp(-t^2 / (2(a \mathbb{E}[Z] + b + c_+ t)))$.
2. **Classical lower-tail bounds for $(a, b)$ self-bounding functions (Theorem 2) and Remark 3**:
   - Unconditional lower-tail bound for all $a, b \geq 0$ and all $t > 0$:
     $$\mathbb{P}(Z - \mathbb{E}[Z] \leq -t) \leq
       \exp\left(-\frac{t^2}{2(a \mathbb{E}[Z] + b + t/3)}\right).$$
   - Strict improvement of Theorem 3(b) over Theorem 2 for $0 \leq a < 1/3$ and $0 < M \leq 1$
     (Remark 3).
3. **Section 3 scaling comparison (`\label{section:scaling}`)**:
   - Rescaling $g(x) = f(x) / M$ of an $(M, a_1, b_1)$ self-bounding function produces an
     $(a_1, b_1 / M)$ self-bounding function (`IsScaledSelfBounding.isSelfBounding_div_const`),
     together with a counterexample showing $b_2 = b_1 / M < M b_1$ for $M > 1, b_1 > 0$.
   - Exact exponent equality between Theorem 4(a) and rescaled Theorem 1(b) whenever
     $\delta(a_1, M)_+ = 2 c_+$, plus the Section 3 comparison against the $b_2 = M b_1$
     expression and the threshold $t \leq \frac{2 b_1}{3}(M - 1 / M)$ for $M > 1$ and
     $a_1 > \frac{M}{3(M - 1)}$.
   - Strict domination of Theorem 4(b) over rescaled Theorem 2 in the lower tail for all
     $M > 0, a_1 \geq 0, b_1 \geq 0, t > 0$.

## Main declarations

* `Papers.«arxiv-2509.22375».boucheronUpperConst`,
  `Papers.«arxiv-2509.22375».two_mul_boucheronUpperConst_eq_deltaPlus_one`: Boucheron's upper-tail
  scale constant $c_+ = \max((3a - 1)/6, 0)$ and its identity $2 c_+ = \delta(a, 1)_+$.
* `Papers.«arxiv-2509.22375».cgf_le_of_isSelfBounding_mcdiarmid`,
  `Papers.«arxiv-2509.22375».measureReal_sub_integral_ge_le_of_isSelfBounding_mcdiarmid`,
  `Papers.«arxiv-2509.22375».cgf_le_of_isSelfBounding_boucheron`,
  `Papers.«arxiv-2509.22375».measureReal_sub_integral_ge_le_of_isSelfBounding_boucheron`:
  Theorem 1 upper-tail CGF and deviation inequalities for $(a, b)$ self-bounding functions.
* `Papers.«arxiv-2509.22375».measureReal_sub_integral_le_neg_of_isSelfBounding`,
  `Papers.«arxiv-2509.22375».remark4_lower_tail_strict_improvement`: unconditional Theorem 2
  lower-tail bound for all $a, b \geq 0, t > 0$ and Remark 3 strict improvement for $a < 1/3$.
* `Papers.«arxiv-2509.22375».measureReal_div_const_sub_integral_ge_le`,
  `Papers.«arxiv-2509.22375».not_rescaled_b_eq_mul_of_one_lt`,
  `Papers.«arxiv-2509.22375».scaling_upper_eq_of_deltaPlus_eq_two_mul`,
  `Papers.«arxiv-2509.22375».scaling_upper_paper_formula_lt_of_deltaPlus_eq`,
  `Papers.«arxiv-2509.22375».scaling_upper_paper_threshold_iff`,
  `Papers.«arxiv-2509.22375».scaling_lower_tail_strictly_better`: Section 3 scaling comparison
  theorems.

## Source correspondence

* `Draft.tex`:
  - Section 2.1, Theorem 1 (`\label{theorem:old_results_upper_tail}`, lines 90–111):
    `boucheronUpperConst`, `cgf_le_of_isSelfBounding_mcdiarmid`,
    `measureReal_sub_integral_ge_le_of_isSelfBounding_mcdiarmid`,
    `cgf_le_of_isSelfBounding_boucheron`,
    `measureReal_sub_integral_ge_le_of_isSelfBounding_boucheron`.
  - Section 2.1, Theorem 2 (`\label{theorem:old_results_lower_tail}`, lines 113–119):
    `measureReal_sub_integral_le_neg_of_isSelfBounding`.
  - Section 3, Remark 3 (lines 182–184): `remark4_lower_tail_strict_improvement`.
  - Section 3 (`\label{section:scaling}`, lines 186–211):
    `measureReal_div_const_sub_integral_ge_le`, `not_rescaled_b_eq_mul_of_one_lt`,
    `scaling_upper_eq_of_deltaPlus_eq_two_mul`,
    `scaling_upper_paper_formula_lt_of_deltaPlus_eq`, `scaling_upper_paper_threshold_iff`,
    `scaling_lower_tail_strictly_better`.
-/

public section

namespace Papers.arxiv_2509_22375

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Classical Upper-Tail Bounds for $(a, b)$ Self-Bounding Functions (Theorem 1) -/

section ClassicalUpperTail

/-- Boucheron–Lugosi–Massart upper-tail scale constant $c_+ = \max((3a - 1) / 6, 0)$. -/
@[expose] noncomputable def boucheronUpperConst (a : ℝ) : ℝ :=
  max ((3 * a - 1) / 6) 0

/-- Definitional unfolding of `boucheronUpperConst`. -/
theorem boucheronUpperConst_def :
    boucheronUpperConst = fun a ↦ max ((3 * a - 1) / 6) 0 :=
  rfl

/-- Pointwise evaluation of `boucheronUpperConst`. -/
@[simp, grind =]
theorem boucheronUpperConst_apply (a : ℝ) :
    boucheronUpperConst a = max ((3 * a - 1) / 6) 0 :=
  rfl

/-- Nonnegativity of `boucheronUpperConst a`. -/
theorem boucheronUpperConst_nonneg (a : ℝ) : 0 ≤ boucheronUpperConst a :=
  le_max_right _ _

/-- Identity $2\,c_+ = \delta(a, 1)_+$ relating `boucheronUpperConst` to `deltaPlus` at $M = 1$. -/
theorem two_mul_boucheronUpperConst_eq_deltaPlus_one (a : ℝ) :
    2 * boucheronUpperConst a = deltaPlus a 1 := by
  by_cases ha : a ≤ 1 / 3
  · rw [deltaPlus_eq_zero_of_le_third ha 1, boucheronUpperConst_apply,
      max_eq_right (by linarith), mul_zero]
  · push Not at ha
    rw [deltaPlus_eq_sub_third_of_le_one ha (by norm_num) le_rfl, boucheronUpperConst_apply,
      max_eq_left (by linarith)]
    ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]

private lemma a_mul_integral_add_b_nonneg_of_selfBounding {f : (∀ i, α i) → ℝ} {a b : ℝ}
    (hf : IsSelfBounding f a b) (hf_meas : Measurable f) :
    0 ≤ a * ∫ y, f y ∂(Measure.pi μ) + b := by
  let P : Measure (∀ i, α i) := Measure.pi μ
  have hf_int : Integrable f P := hf.toScaled.integrable_of_measurable hf_meas P
  have hpt : ∀ x, (0 : ℝ) ≤ a * f x + b := fun x ↦
    (Finset.sum_nonneg fun i _ ↦ hf.toScaled.sub_coordInf_nonneg x i).trans
      (hf.toScaled.sum_sub_coordInf_le x)
  have hint : ∫ _, (0 : ℝ) ∂P ≤ ∫ x, (a * f x + b) ∂P :=
    integral_mono (integrable_const 0)
      (Integrable.add (hf_int.const_mul a) (integrable_const b)) hpt
  rw [integral_zero, integral_add (hf_int.const_mul a) (integrable_const b),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const, probReal_univ, one_smul]
    at hint
  exact hint

/-- **Theorem 1(a) (McDiarmid–Reed CGF bound for $(a, b)$ self-bounding functions)**: for every
measurable $(a, b)$ self-bounding function $f$ with measurable coordinate infima and every
$0 \leq \lambda$ with $a \lambda < 1$,
$$\log \mathbb{E}[e^{\lambda (Z - \mathbb{E}[Z])}]
  \leq \frac{a \mathbb{E}[Z] + b}{2(1 - a \lambda)} \lambda^2.$$ -/
theorem cgf_le_of_isSelfBounding_mcdiarmid {f : (∀ i, α i) → ℝ} {a b : ℝ}
    (hf : IsSelfBounding f a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam_lt : a * lam < 1) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    cgf (fun x ↦ f x - E_Z) P lam ≤ ((a * E_Z + b) / (2 * (1 - a * lam))) * lam ^ 2 := by
  intro P E_Z
  have ha : 0 ≤ a := hf.toScaled.nonneg_params.2.1
  have hv : 0 ≤ a * E_Z + b := a_mul_integral_add_b_nonneg_of_selfBounding μ hf hf_meas
  have h1 : a * 1 * lam < 2 := by linarith
  have hcgf := cgf_le_of_isScaledSelfBounding μ hf.toScaled hf_meas hg_meas hlam0 h1
  dsimp only at hcgf
  have hden1 : 0 < 2 * (1 - a * lam) := by linarith
  have hden_le : 2 * (1 - a * lam) ≤ 2 * (1 - a * 1 * lam / 2) := by
    have : 0 ≤ a * lam := mul_nonneg ha hlam0
    linarith
  have hfrac :
      ((a * E_Z + b) * 1 * lam ^ 2) / (2 * (1 - a * 1 * lam / 2)) ≤
        ((a * E_Z + b) * 1 * lam ^ 2) / (2 * (1 - a * lam)) :=
    div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hv zero_le_one) (sq_nonneg lam))
      hden1 hden_le
  refine (hcgf.trans hfrac).trans_eq ?_
  ring

/-- **Theorem 1(a) (McDiarmid–Reed upper-tail bound for $(a, b)$ self-bounding functions)**: for
every measurable $(a, b)$ self-bounding function $f$ with measurable coordinate infima and every
$t > 0$,
$$\mathbb{P}(Z - \mathbb{E}[Z] \geq t)
  \leq \exp\left(-\frac{t^2}{2(a \mathbb{E}[Z] + b + a t)}\right).$$ -/
theorem measureReal_sub_integral_ge_le_of_isSelfBounding_mcdiarmid {f : (∀ i, α i) → ℝ} {a b : ℝ}
    (hf : IsSelfBounding f a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) {t : ℝ} (ht : 0 < t) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    P.real {x | t ≤ f x - E_Z} ≤
      Real.exp (-(t ^ 2 / (2 * (a * E_Z + b + a * t)))) := by
  intro P E_Z
  have ha : 0 ≤ a := hf.toScaled.nonneg_params.2.1
  have hv : 0 ≤ a * E_Z + b := a_mul_integral_add_b_nonneg_of_selfBounding μ hf hf_meas
  have h3 := measureReal_sub_integral_ge_le μ hf.toScaled hf_meas hg_meas ht
  dsimp only at h3
  refine h3.trans (Real.exp_le_exp.mpr ?_)
  have hden_le : 2 * (a * E_Z + b) + a * t ≤ 2 * (a * E_Z + b + a * t) := by
    nlinarith
  have hdiv :
      t ^ 2 / (2 * (a * E_Z + b + a * t)) ≤ t ^ 2 / (2 * (a * E_Z + b) + a * t) := by
    by_cases hzero : 2 * (a * E_Z + b) + a * t = 0
    · have hzero2 : 2 * (a * E_Z + b + a * t) = 0 := by nlinarith
      simp [hzero, hzero2]
    · have hpos1 : 0 < 2 * (a * E_Z + b) + a * t :=
        lt_of_le_of_ne (by nlinarith) (Ne.symm hzero)
      exact div_le_div_of_nonneg_left (sq_nonneg t) hpos1 hden_le
  linarith

/-- **Theorem 1(b) (Boucheron–Lugosi–Massart CGF bound for $(a, b)$ self-bounding functions)**:
for every measurable $(a, b)$ self-bounding function $f$ with measurable coordinate infima and
every $0 \leq \lambda$ with $c_+ \lambda < 1$,
$$\log \mathbb{E}[e^{\lambda (Z - \mathbb{E}[Z])}]
  \leq \frac{a \mathbb{E}[Z] + b}{2(1 - c_+ \lambda)} \lambda^2.$$ -/
theorem cgf_le_of_isSelfBounding_boucheron {f : (∀ i, α i) → ℝ} {a b : ℝ}
    (hf : IsSelfBounding f a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam_lt : boucheronUpperConst a * lam < 1) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    cgf (fun x ↦ f x - E_Z) P lam ≤
      ((a * E_Z + b) / (2 * (1 - boucheronUpperConst a * lam))) * lam ^ 2 := by
  intro P E_Z
  have hdp : deltaPlus a 1 = 2 * boucheronUpperConst a :=
    (two_mul_boucheronUpperConst_eq_deltaPlus_one a).symm
  have hlt : deltaPlus a 1 * 1 * lam < 2 := by
    rw [hdp]
    linarith
  have hcgf := cgf_le_deltaPlus μ hf.toScaled hf_meas hg_meas hlam0 hlt
  dsimp only at hcgf
  rw [hdp] at hcgf
  refine hcgf.trans_eq ?_
  ring

/-- **Theorem 1(b) (Boucheron–Lugosi–Massart upper-tail bound for $(a, b)$ self-bounding
functions)**: for every measurable $(a, b)$ self-bounding function $f$ with measurable coordinate
infima and every $t > 0$,
$$\mathbb{P}(Z - \mathbb{E}[Z] \geq t)
  \leq \exp\left(-\frac{t^2}{2(a \mathbb{E}[Z] + b + c_+ t)}\right).$$ -/
theorem measureReal_sub_integral_ge_le_of_isSelfBounding_boucheron {f : (∀ i, α i) → ℝ} {a b : ℝ}
    (hf : IsSelfBounding f a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) {t : ℝ} (ht : 0 < t) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    P.real {x | t ≤ f x - E_Z} ≤
      Real.exp (-(t ^ 2 / (2 * (a * E_Z + b + boucheronUpperConst a * t)))) := by
  intro P E_Z
  have h4 := measureReal_sub_integral_ge_le_deltaPlus μ hf.toScaled hf_meas hg_meas ht
  dsimp only at h4
  rw [← two_mul_boucheronUpperConst_eq_deltaPlus_one a] at h4
  refine h4.trans_eq ?_
  congr 1
  ring

end ClassicalUpperTail

/-! ### 2. Classical Lower-Tail Bound (Theorem 2) and Remark 3 -/

section ClassicalLowerTail

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- **Theorem 2 (unconditional lower-tail bound for $(a, b)$ self-bounding functions)**: for all
$a, b \geq 0$ and all $t > 0$,
$$\mathbb{P}(Z - \mathbb{E}[Z] \leq -t)
  \leq \exp\left(-\frac{t^2}{2(a \mathbb{E}[Z] + b + t / 3)}\right).$$ -/
theorem measureReal_sub_integral_le_neg_of_isSelfBounding
    {f : (∀ i, α i) → ℝ} {a b : ℝ}
    (hf : IsSelfBounding f a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) {t : ℝ} (ht : 0 < t) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    P.real {x | f x - E_Z ≤ -t} ≤
      Real.exp (-(t ^ 2 / (2 * (a * E_Z + b + t / 3)))) := by
  have h := measureReal_sub_integral_le_neg_subGamma_third μ hf.toScaled hf_meas hg_meas ht
  refine h.trans_eq ?_
  congr 1
  ring

/-- **Remark 3 strict lower-tail improvement**: for $0 \leq a < 1/3$, $0 < M \leq 1$, $b \geq 0$,
$\mathbb{E}[Z] \geq 0$, and $t > 0$ with $a \mathbb{E}[Z] + b + a t > 0$ (i.e., $a > 0$ or $b > 0$),
the exponent in Theorem 3(b) strictly dominates the exponent in Theorem 2:
$$\exp\left(-\frac{1}{M}\frac{t^2}{2(a \mathbb{E}[Z] + b) + a t}\right)
  < \exp\left(-\frac{t^2}{2(a \mathbb{E}[Z] + b + t / 3)}\right).$$ -/
theorem remark4_lower_tail_strict_improvement
    {M a b ez t : ℝ} (hM0 : 0 < M) (hM1 : M ≤ 1) (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (hb : 0 ≤ b) (hez : 0 ≤ ez) (ht : 0 < t)
    (hpos : 0 < a * ez + b + a * t) :
    Real.exp (-(1 / M) * (t ^ 2 / (2 * (a * ez + b) + a * t))) <
      Real.exp (-(t ^ 2 / (2 * (a * ez + b + t / 3)))) := by
  rw [Real.exp_lt_exp]
  have hv : 0 ≤ a * ez + b := by positivity
  have hden1 : 0 < 2 * (a * ez + b) + a * t := by linarith
  have hden2 : 0 < 2 * (a * ez + b + t / 3) := by linarith
  have hden_lt : 2 * (a * ez + b) + a * t < 2 * (a * ez + b + t / 3) := by nlinarith
  have hdiv_lt :
      t ^ 2 / (2 * (a * ez + b + t / 3)) < t ^ 2 / (2 * (a * ez + b) + a * t) :=
    div_lt_div_of_pos_left (sq_pos_of_pos ht) hden1 hden_lt
  have hinv_ge : 1 ≤ 1 / M := one_le_one_div hM0 hM1
  have hq_pos : 0 < t ^ 2 / (2 * (a * ez + b) + a * t) := div_pos (sq_pos_of_pos ht) hden1
  nlinarith

end ClassicalLowerTail

/-! ### 3. Section 3 Scaling Comparison (`\label{section:scaling}`) -/

section ScalingComparison

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- **Rescaled upper-tail bound via Theorem 1(b)**: applying Theorem 1(b) to the rescaled
$(a_1, b_1 / M)$ self-bounding function $g(x) = f(x) / M$ at deviation $t > 0$ yields
$$\mathbb{P}(Z - \mathbb{E}[Z] \geq M t)
  = \mathbb{P}(g(X) - \mathbb{E}[g(X)] \geq t)
  \leq \exp\left(-\frac{t^2}{2(a_1 (\mathbb{E}[Z] / M) + b_1 / M + c_+ t)}\right).$$ -/
theorem measureReal_div_const_sub_integral_ge_le
    {f : (∀ i, α i) → ℝ} {M a₁ b₁ : ℝ}
    (hf : IsScaledSelfBounding f M a₁ b₁) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) {t : ℝ} (ht : 0 < t) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    let cPlus : ℝ := boucheronUpperConst a₁
    P.real {x | M * t ≤ f x - E_Z} ≤
      Real.exp (-(t ^ 2 / (2 * (a₁ * (E_Z / M) + b₁ / M + cPlus * t)))) := by
  intro P E_Z cPlus
  have hM : 0 < M := hf.nonneg_params.1
  let g : (∀ i, α i) → ℝ := fun x ↦ f x / M
  have hg_sb : IsSelfBounding g a₁ (b₁ / M) := hf.isSelfBounding_div_const
  have hg_m : Measurable g := hf_meas.div_const M
  have hginf_m : ∀ i, Measurable (coordInf g i) := by
    intro i
    have heq : coordInf g i = fun x ↦ coordInf f i x / M := by
      ext x
      by_cases hne : Nonempty (α i)
      · refine le_antisymm ?_ ?_
        · have hle : coordInf g i x * M ≤ coordInf f i x := by
            refine le_ciInf fun y ↦ ?_
            have hbdd : BddBelow (Set.range fun y' ↦ g (Function.update x i y')) := by
              refine ⟨coordInf f i x / M, ?_⟩
              rintro _ ⟨y', rfl⟩
              exact div_le_div_of_nonneg_right
                (coordInf_le (hf.bddBelow_range_update x i) y') hM.le
            have h1 : coordInf g i x ≤ g (Function.update x i y) := coordInf_le hbdd y
            exact (le_div_iff₀ hM).mp h1
          exact (le_div_iff₀ hM).mpr hle
        · refine le_ciInf fun y ↦ ?_
          exact div_le_div_of_nonneg_right (coordInf_le (hf.bddBelow_range_update x i) y) hM.le
      · have hemp : IsEmpty (α i) := not_nonempty_iff.mp hne
        simp [coordInf_def]
    rw [heq]
    exact (hg_meas i).div_const M
  have hbouch := measureReal_sub_integral_ge_le_of_isSelfBounding_boucheron μ hg_sb hg_m hginf_m ht
  dsimp only at hbouch
  have hE_g : ∫ y, g y ∂P = E_Z / M := integral_div M f
  have hset : {x | M * t ≤ f x - E_Z} = {x | t ≤ g x - ∫ y, g y ∂P} := by
    ext x
    simp only [mem_ofPred_eq, g, hE_g, ← sub_div, le_div_iff₀ hM]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine hbouch.trans_eq ?_
  rw [hE_g]

/-- **Section 3 erratum witness**: for $M > 1$ and $b_1 > 0$, the zero function on `Fin 1 → Bool`
is $(M, 0, b_1)$ self-bounding and $g = f / M$ is $(0, b_1 / M)$ self-bounding with
$b_1 / M < M b_1$. -/
theorem not_rescaled_b_eq_mul_of_one_lt {M b₁ : ℝ} (hM : 1 < M) (hb : 0 < b₁) :
    IsScaledSelfBounding (fun _ : Fin 1 → Bool ↦ (0 : ℝ)) M 0 b₁ ∧
      IsSelfBounding (fun _ : Fin 1 → Bool ↦ (0 : ℝ) / M) 0 (b₁ / M) ∧
      b₁ / M < M * b₁ := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  have h0 : IsScaledSelfBounding (fun _ : Fin 1 → Bool ↦ (0 : ℝ)) M 0 b₁ := by
    rw [isScaledSelfBounding_iff]
    refine ⟨hM0, le_rfl, hb.le, fun x i ↦ ?_, fun x ↦ ?_⟩
    · have hci : coordInf (fun _ : Fin 1 → Bool ↦ (0 : ℝ)) i x = 0 := by
        simp [coordInf_def]
      rw [hci]
      exact ⟨by norm_num, by linarith⟩
    · have hci : ∀ i, coordInf (fun _ : Fin 1 → Bool ↦ (0 : ℝ)) i x = 0 := fun i ↦ by
        simp [coordInf_def]
      simp [hci, hb.le]
  refine ⟨h0, h0.isSelfBounding_div_const, ?_⟩
  rw [div_lt_iff₀ hM0]
  have h1 : 1 < M * M := by nlinarith
  nlinarith

/-- **Section 3 upper-tail exact equivalence when $\delta(a_1, M)_+ = 2 c_+$**: under the exact
rescaled parameter $b_2 = b_1 / M$, Theorem 4(a) at deviation $M t$ yields the exact same
concentration bound as Theorem 1(b) applied to $g(x) = f(x) / M$ whenever
$\delta(a_1, M)_+ = 2 c_+$. -/
theorem scaling_upper_eq_of_deltaPlus_eq_two_mul
    {M a₁ b₁ ez t : ℝ} (hM : 0 < M) (hdp : deltaPlus a₁ M = 2 * boucheronUpperConst a₁) :
    Real.exp (-(1 / M) * ((M * t) ^ 2 / (2 * (a₁ * ez + b₁) + deltaPlus a₁ M * (M * t)))) =
      Real.exp (-(t ^ 2 / (2 * (a₁ * (ez / M) + b₁ / M + boucheronUpperConst a₁ * t)))) := by
  congr 1
  rw [hdp]
  field_simp [hM.ne']

/-- **Section 3 upper-tail comparison against the paper's $b_2 = M b_1$ expression**: for $M > 1$
and $\delta(a_1, M)_+ = 2 c_+$, the denominator $\frac{2 b_1}{M} + \delta(a_1, M)_+ t$ in
Theorem 4(a) is strictly smaller than $2 M b_1 + 2 c_+ t$ whenever $b_1 > 0$, and equal when
$b_1 = 0$. -/
theorem scaling_upper_paper_formula_lt_of_deltaPlus_eq
    {M a₁ b₁ t : ℝ} (hM : 1 < M)
    (hdp : deltaPlus a₁ M = 2 * boucheronUpperConst a₁) :
    (b₁ = 0 → 2 * b₁ / M + deltaPlus a₁ M * t = 2 * M * b₁ + 2 * boucheronUpperConst a₁ * t) ∧
      (0 < b₁ → 2 * b₁ / M + deltaPlus a₁ M * t < 2 * M * b₁ + 2 * boucheronUpperConst a₁ * t) := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  rw [hdp]
  refine ⟨fun hb0 ↦ by simp [hb0], fun hb_pos ↦ ?_⟩
  have hlt : 2 * b₁ / M < 2 * M * b₁ := by
    rw [div_lt_iff₀ hM0]
    have h1 : 1 < M * M := by nlinarith
    nlinarith
  linarith

/-- **Section 3 upper-tail exact threshold equivalence (`Draft.tex` lines 204–209)**: for $M > 1$
and $a_1 > \frac{M}{3(M - 1)}$ (where $2 c_+ = a_1 - 1/3$ and $\delta(a_1, M)_+ = a_1$),
$$\frac{2 b_1}{M} + \delta(a_1, M)_+ t \leq 2 M b_1 + 2 c_+ t
  \iff t \leq 6 b_1 \left(M - \frac{1}{M}\right).$$ -/
theorem scaling_upper_paper_threshold_iff
    {M a₁ b₁ t : ℝ} (hM : 1 < M) (ha : M / (3 * (M - 1)) < a₁) :
    2 * b₁ / M + deltaPlus a₁ M * t ≤ 2 * M * b₁ + 2 * boucheronUpperConst a₁ * t ↔
      t ≤ 6 * b₁ * (M - 1 / M) := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hM1 : 0 < M - 1 := sub_pos.mpr hM
  have ha_third : 1 / 3 < a₁ := by
    have hgt : 1 / 3 < M / (3 * (M - 1)) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    exact hgt.trans ha
  have hdp : deltaPlus a₁ M = a₁ :=
    deltaPlus_eq_self_of_not_sub_third ha_third
      (fun h ↦ not_le.mpr hM h.2)
      (fun h ↦ not_lt.mpr ha.le h.2)
  have hc : 2 * boucheronUpperConst a₁ = a₁ - 1 / 3 := by
    rw [boucheronUpperConst_apply, max_eq_left (by linarith)]
    ring
  rw [hdp, hc]
  have hrhs_mul : (6 * b₁ * (M - 1 / M)) * M = 6 * b₁ * (M ^ 2 - 1) := by
    field_simp [hM0.ne']
  constructor <;> intro h
  · have hmul : (2 * b₁ / M + a₁ * t) * M ≤ (2 * M * b₁ + (a₁ - 1 / 3) * t) * M :=
      mul_le_mul_of_nonneg_right h hM0.le
    rw [add_mul, div_mul_cancel₀ _ hM0.ne'] at hmul
    have h1 : t * M ≤ (6 * b₁ * (M - 1 / M)) * M := by nlinarith
    exact le_of_mul_le_mul_right h1 hM0
  · have h1 : t * M ≤ 6 * b₁ * (M ^ 2 - 1) := by
      have hmul := mul_le_mul_of_nonneg_right h hM0.le
      linarith
    have h2 : (2 * b₁ / M + a₁ * t) * M ≤ (2 * M * b₁ + (a₁ - 1 / 3) * t) * M := by
      have heq : (2 * b₁ / M + a₁ * t) * M = 2 * b₁ + a₁ * t * M := by field_simp [hM0.ne']
      rw [heq]
      nlinarith
    exact le_of_mul_le_mul_right h2 hM0

/-- **Section 3 upper-tail sufficient threshold (`Draft.tex` eq. (26))**: for $M > 1$, $b_1 \geq 0$,
and $a_1 > \frac{M}{3(M - 1)}$, the paper's threshold $t \leq \frac{2 b_1}{3}(M - \frac{1}{M})$
implies $\frac{2 b_1}{M} + \delta(a_1, M)_+ t \leq 2 M b_1 + 2 c_+ t$. -/
theorem scaling_upper_paper_sufficient
    {M a₁ b₁ t : ℝ} (hM : 1 < M) (hb : 0 ≤ b₁) (ha : M / (3 * (M - 1)) < a₁)
    (ht : t ≤ (2 * b₁ / 3) * (M - 1 / M)) :
    2 * b₁ / M + deltaPlus a₁ M * t ≤ 2 * M * b₁ + 2 * boucheronUpperConst a₁ * t := by
  rw [scaling_upper_paper_threshold_iff hM ha]
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hsub_nn : 0 ≤ M - 1 / M := by
    have h1 : 1 / M ≤ 1 := div_le_one_of_le₀ hM.le hM0.le
    linarith
  have hle : (2 * b₁ / 3) * (M - 1 / M) ≤ 6 * b₁ * (M - 1 / M) := by nlinarith
  exact ht.trans hle

/-- **Section 3 lower-tail strict superiority**: for all $M > 0$, $a_1 \geq 0$, $b_1 \geq 0$,
$\mathbb{E}[Z] \geq 0$, and $t > 0$ with $a_1 \mathbb{E}[Z] + b_1 + \delta(a_1, M)_- M t > 0$
(i.e., $a_1 > 0$ or $b_1 > 0$), Theorem 4(b) at deviation $M t$ always provides a strictly smaller
upper bound than rescaling $g(x) = f(x) / M$ and applying Theorem 2:
$$\exp\left(-\frac{1}{M}\frac{(M t)^2}{2(a_1 \mathbb{E}[Z] + b_1) + \delta(a_1, M)_- (M t)}\right)
  < \exp\left(-\frac{t^2}{2(a_1 (\mathbb{E}[Z] / M) + b_1 / M + t / 3)}\right).$$ -/
theorem scaling_lower_tail_strictly_better
    {M a₁ b₁ ez t : ℝ} (hM : 0 < M) (ha : 0 ≤ a₁) (hb : 0 ≤ b₁) (hez : 0 ≤ ez) (ht : 0 < t)
    (hpos : 0 < a₁ * ez + b₁ + deltaMinus a₁ M * (M * t)) :
    Real.exp (-(1 / M) * ((M * t) ^ 2 / (2 * (a₁ * ez + b₁) + deltaMinus a₁ M * (M * t)))) <
      Real.exp (-(t ^ 2 / (2 * (a₁ * (ez / M) + b₁ / M + t / 3)))) := by
  rw [Real.exp_lt_exp]
  have hdelta_lt : deltaMinus a₁ M < 2 / 3 := by
    by_cases ha3 : 1 / 3 ≤ a₁
    · rw [deltaMinus_eq_zero_of_third_le ha3 M]
      norm_num
    · push Not at ha3
      rw [deltaMinus_eq_self_of_lt_third ha3 M]
      linarith
  have hrewrite1 :
      (1 / M) * ((M * t) ^ 2 / (2 * (a₁ * ez + b₁) + deltaMinus a₁ M * (M * t))) =
        M * t ^ 2 / (2 * (a₁ * ez + b₁) + deltaMinus a₁ M * (M * t)) := by
    field_simp [hM.ne']
  have hrewrite2 :
      t ^ 2 / (2 * (a₁ * (ez / M) + b₁ / M + t / 3)) =
        M * t ^ 2 / (2 * (a₁ * ez + b₁) + (2 / 3) * (M * t)) := by
    field_simp [hM.ne']
  rw [neg_mul, hrewrite1, hrewrite2, neg_lt_neg_iff]
  have hv : 0 ≤ a₁ * ez + b₁ := by positivity
  have hdm : 0 ≤ deltaMinus a₁ M := deltaMinus_nonneg ha M
  have hden1 : 0 < 2 * (a₁ * ez + b₁) + deltaMinus a₁ M * (M * t) := by linarith
  have hden2 : 0 < 2 * (a₁ * ez + b₁) + (2 / 3) * (M * t) := by positivity
  have hden_lt :
      2 * (a₁ * ez + b₁) + deltaMinus a₁ M * (M * t) <
        2 * (a₁ * ez + b₁) + (2 / 3) * (M * t) := by
    nlinarith [mul_pos hM ht]
  exact div_lt_div_of_pos_left (mul_pos hM (sq_pos_of_pos ht)) hden1 hden_lt

end ScalingComparison

end Papers.arxiv_2509_22375
