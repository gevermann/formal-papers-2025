module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, Ana Maria Acu, Margareta
   Heilmann, Ioan Rasa, "A representation for the integral kernel of the composition of
   multivariate Bernstein-Durrmeyer operators", arXiv:2512.17297v1,
   https://arxiv.org/abs/2512.17297v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17297.DurrmeyerOperator

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Composition Kernel and Intermediate Algebraic Identities

This module defines the multivariate composition kernel $K_{m,n}(x, y)$ of $M_m \circ M_n$ and
proves its integral-convolution properties and intermediate combinatorial reductions from Section 3
of Abel, Acu, Heilmann, and Rașa (`arXiv:2512.17297`):

- **Composition kernel and operator composition**: definition of $K_{m,n}(x, y)$, joint and
  separate continuity, nonnegativity on $\mathbb{S}^d$, kernel convolution
  $K_{m,n}(x, y) = \int_{\mathbb{S}^d} K_m(x, t) K_n(t, y)\,\mathrm{d}t$, and the integral
  representation $((M_m \circ M_n) f)(x) = \int_{\mathbb{S}^d} f(y) K_{m,n}(x, y)\,\mathrm{d}y$ on
  $L^1(\mathbb{S}^d)$, $L^p(\mathbb{S}^d)$ ($1 \le p \le \infty$), and $C(\mathbb{S}^d)$.
- **Section 3 algebraic proof identities**: the factorial double-sum expansion of $K_{m,n}(x, y)$,
  the inner-sum identity expanding $\sum_{|\alpha| = n} B_\alpha(y) \frac{(\alpha + \beta)!}
  {\alpha!}$, and the outer-sum multinomial shift identities (both filtered on $\mathbb{N}$ and
  unrestricted via `intMultinomial` on $\mathbb{Z}$).

## Main declarations

- `Papers.«arxiv-2512.17297».simplexDurrmeyerCompKernel`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerCompKernel_def`,
  `Papers.«arxiv-2512.17297».continuous_simplexDurrmeyerCompKernel`,
  `Papers.«arxiv-2512.17297».continuous_simplexDurrmeyerCompKernel_left`,
  `Papers.«arxiv-2512.17297».continuous_simplexDurrmeyerCompKernel_right`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerCompKernel_nonneg`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerCompKernel_eq_setIntegral`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerOp_comp_apply`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerOp_comp_apply_of_memLp`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerOp_comp_apply_of_continuousOn`.
- `Papers.«arxiv-2512.17297».simplexDurrmeyerCompKernel_eq_double_sum_factorial`,
  `Papers.«arxiv-2512.17297».sum_multinomial_sub_mul_pow`,
  `Papers.«arxiv-2512.17297».sum_intMultinomial_sub_mul_pow`,
  `Papers.«arxiv-2512.17297».sum_simplexBernsteinEval_mul_prod_choose`,
  `Papers.«arxiv-2512.17297».sum_simplexBernsteinEval_mul_factorial_div`,
  `Papers.«arxiv-2512.17297».sum_multinomial_mul_simplexBernsteinEval_counterexample_val`,
  `Papers.«arxiv-2512.17297».not_forall_sum_multinomial_mul_simplexBernsteinEval_eq_pow`.

## Source correspondence

- `AAHR-Kernel-representations-multivariate-arXiv.tex`
  (`arXiv:2512.17297`), Section 3 (`The main result and its proof`, lines 273–386):
  - Lines 273–285 & 300–307: definition of $K_{m,n}(x, y)$ and integral representation of
    $((M_m \circ M_n) f)(x)$ (`simplexDurrmeyerCompKernel`,
    `simplexDurrmeyerCompKernel_eq_setIntegral`, `simplexDurrmeyerOp_comp_apply`).
  - Lines 318–386: factorial double-sum reduction, inner-sum expansion, and shifted multinomial
    sum identities (`simplexDurrmeyerCompKernel_eq_double_sum_factorial`,
    `sum_simplexBernsteinEval_mul_factorial_div`, `sum_multinomial_sub_mul_pow`,
    `sum_intMultinomial_sub_mul_pow`).
-/

@[expose] public section

namespace Papers.arxiv_2512_17297

open MeasureTheory Set WithLp
open scoped BigOperators ENNReal

/-! ### Part 1: Multivariate composition kernel and operator composition -/

/-- The integral kernel $K_{m,n}(x, y)$ of the composition $M_m \circ M_n$ of two $d$-variate
Bernstein–Durrmeyer operators on $\mathbb{R}^d \times \mathbb{R}^d$. -/
noncomputable def simplexDurrmeyerCompKernel (d m n : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ β ∈ MvPolynomial.simplexIndex d m,
    ∑ α ∈ MvPolynomial.simplexIndex d n,
      simplexBernsteinEval d α y * simplexBernsteinEval d β x *
        (1 / (simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d α) *
          simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d β))) *
        simplexInner d (simplexBernsteinEval d α) (simplexBernsteinEval d β)

/-- Definitional formula for `simplexDurrmeyerCompKernel`. -/
theorem simplexDurrmeyerCompKernel_def (d m n : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerCompKernel d m n x y =
      ∑ β ∈ MvPolynomial.simplexIndex d m,
        ∑ α ∈ MvPolynomial.simplexIndex d n,
          simplexBernsteinEval d α y * simplexBernsteinEval d β x *
            (1 / (simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d α) *
              simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d β))) *
            simplexInner d (simplexBernsteinEval d α) (simplexBernsteinEval d β) := rfl

/-- Joint continuity of `simplexDurrmeyerCompKernel d m n` on $\mathbb{R}^d \times \mathbb{R}^d$. -/
@[fun_prop]
theorem continuous_simplexDurrmeyerCompKernel (d m n : ℕ) :
    Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      simplexDurrmeyerCompKernel d m n p.1 p.2 := by
  simp_rw [simplexDurrmeyerCompKernel_def]
  exact continuous_finsetSum _ fun β _ ↦ continuous_finsetSum _ fun α _ ↦
    ((((continuous_simplexBernsteinEval d α).comp continuous_snd).mul
      ((continuous_simplexBernsteinEval d β).comp continuous_fst)).mul
      continuous_const).mul continuous_const

/-- Continuity of `x ↦ simplexDurrmeyerCompKernel d m n x y` in the first variable. -/
theorem continuous_simplexDurrmeyerCompKernel_left (d m n : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    Continuous fun x ↦ simplexDurrmeyerCompKernel d m n x y := by
  simp_rw [simplexDurrmeyerCompKernel_def]
  exact continuous_finsetSum _ fun β _ ↦ continuous_finsetSum _ fun α _ ↦
    (((continuous_const.mul (continuous_simplexBernsteinEval d β)).mul
      continuous_const).mul continuous_const)

/-- Continuity of `y ↦ simplexDurrmeyerCompKernel d m n x y` in the second variable. -/
theorem continuous_simplexDurrmeyerCompKernel_right (d m n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (simplexDurrmeyerCompKernel d m n x) := by
  change Continuous fun y ↦ simplexDurrmeyerCompKernel d m n x y
  simp_rw [simplexDurrmeyerCompKernel_def]
  exact continuous_finsetSum _ fun β _ ↦ continuous_finsetSum _ fun α _ ↦
    ((((continuous_simplexBernsteinEval d α).mul continuous_const).mul
      continuous_const).mul continuous_const)

/-- Nonnegativity $K_{m,n}(x, y) \ge 0$ for $x, y \in \mathrm{fullSimplex}(d)$. -/
theorem simplexDurrmeyerCompKernel_nonneg {d m n : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ TauCeti.fullSimplex d) (hy : y ∈ TauCeti.fullSimplex d) :
    0 ≤ simplexDurrmeyerCompKernel d m n x y := by
  rw [simplexDurrmeyerCompKernel_def]
  refine Finset.sum_nonneg fun β _ ↦ Finset.sum_nonneg fun α _ ↦ ?_
  have hIα := simplexInner_one_simplexBernsteinEval_pos d α
  have hIβ := simplexInner_one_simplexBernsteinEval_pos d β
  have hIαβ : 0 ≤ simplexInner d (simplexBernsteinEval d α) (simplexBernsteinEval d β) := by
    rw [simplexInner_simplexBernsteinEval]
    exact mul_nonneg (div_nonneg (by positivity) (by positivity))
      (simplexInner_one_simplexBernsteinEval_pos d (α + β)).le
  exact mul_nonneg (mul_nonneg
    (mul_nonneg (simplexBernsteinEval_nonneg α hy) (simplexBernsteinEval_nonneg β hx))
    (one_div_nonneg.mpr (mul_pos hIα hIβ).le)) hIαβ

/-- Convolution representation $K_{m,n}(x, y) = \int_{\mathbb{S}^d} K_m(x, t) K_n(t, y)\,
\mathrm{d}t$ for all $x, y \in \mathbb{R}^d$. -/
theorem simplexDurrmeyerCompKernel_eq_setIntegral (d m n : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerCompKernel d m n x y =
      ∫ t in TauCeti.fullSimplex d,
        simplexDurrmeyerKernel d m x t * simplexDurrmeyerKernel d n t y := by
  have hK : IsCompact (TauCeti.fullSimplex d) := TauCeti.isCompact_fullSimplex d
  let term (β α : Fin (d + 1) → ℕ) (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
    ((simplexBernsteinEval d β x * simplexBernsteinEval d β t) /
      simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d β)) *
      ((simplexBernsteinEval d α t * simplexBernsteinEval d α y) /
        simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d α))
  have hcont (β α : Fin (d + 1) → ℕ) : Continuous (term β α) :=
    ((continuous_const.mul (continuous_simplexBernsteinEval d β)).div_const _).mul
      (((continuous_simplexBernsteinEval d α).mul continuous_const).div_const _)
  have hint_inner (β : Fin (d + 1) → ℕ) :
      ∀ α ∈ MvPolynomial.simplexIndex d n,
        IntegrableOn (term β α) (TauCeti.fullSimplex d) volume :=
    fun α _ ↦ (hcont β α).continuousOn.integrableOn_compact hK
  have hint_outer :
      ∀ β ∈ MvPolynomial.simplexIndex d m,
        IntegrableOn (fun t ↦ ∑ α ∈ MvPolynomial.simplexIndex d n, term β α t)
          (TauCeti.fullSimplex d) volume :=
    fun β _ ↦ (continuous_finsetSum _ fun α _ ↦ hcont β α).continuousOn.integrableOn_compact hK
  have hexp : ∀ t : EuclideanSpace ℝ (Fin d),
      simplexDurrmeyerKernel d m x t * simplexDurrmeyerKernel d n t y =
        ∑ β ∈ MvPolynomial.simplexIndex d m, ∑ α ∈ MvPolynomial.simplexIndex d n, term β α t := by
    intro t
    rw [simplexDurrmeyerKernel_def, simplexDurrmeyerKernel_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun β _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [integral_finsetSum _ hint_outer, simplexDurrmeyerCompKernel_def]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [integral_finsetSum _ (hint_inner β)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hrew : ∀ t : EuclideanSpace ℝ (Fin d),
      term β α t =
        (simplexBernsteinEval d α y * simplexBernsteinEval d β x *
          (1 / (simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d α) *
            simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d β)))) *
          (simplexBernsteinEval d α t * simplexBernsteinEval d β t) := fun t ↦ by
    dsimp only [term]
    ring
  simp_rw [hrew]
  rw [integral_const_mul, ← simplexInner_def]

/-- Integral-kernel representation $((M_m \circ M_n) f)(x) =
\int_{\mathbb{S}^d} f(y) K_{m,n}(x, y)\,\mathrm{d}y$ for $f \in L^1(\mathbb{S}^d)$ and all
$x \in \mathbb{R}^d$. -/
theorem simplexDurrmeyerOp_comp_apply {d m n : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IntegrableOn f (TauCeti.fullSimplex d) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerOp d m (simplexDurrmeyerOp d n f) x =
      ∫ y in TauCeti.fullSimplex d, f y * simplexDurrmeyerCompKernel d m n x y := by
  have hK : IsCompact (TauCeti.fullSimplex d) := TauCeti.isCompact_fullSimplex d
  let c (β α : Fin (d + 1) → ℕ) : ℝ :=
    simplexBernsteinEval d β x *
      (1 / (simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d α) *
        simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d β))) *
      simplexInner d (simplexBernsteinEval d α) (simplexBernsteinEval d β)
  have hlhs : simplexDurrmeyerOp d m (simplexDurrmeyerOp d n f) x =
      ∑ β ∈ MvPolynomial.simplexIndex d m,
        ∑ α ∈ MvPolynomial.simplexIndex d n,
          simplexInner d f (simplexBernsteinEval d α) * c β α := by
    rw [simplexDurrmeyerOp_def]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hfn : simplexDurrmeyerOp d n f = fun t ↦
        ∑ α ∈ MvPolynomial.simplexIndex d n,
          (simplexInner d f (simplexBernsteinEval d α) /
            simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d α)) *
            simplexBernsteinEval d α t :=
      funext (simplexDurrmeyerOp_def d n f)
    have hint_sum : ∀ α ∈ MvPolynomial.simplexIndex d n,
        IntegrableOn (fun t ↦
          ((simplexInner d f (simplexBernsteinEval d α) /
            simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d α)) *
            simplexBernsteinEval d α t) * simplexBernsteinEval d β t)
          (TauCeti.fullSimplex d) volume := fun α _ ↦
      ((continuous_const.mul (continuous_simplexBernsteinEval d α)).mul
        (continuous_simplexBernsteinEval d β)).continuousOn.integrableOn_compact hK
    rw [hfn, simplexInner_finsetSum_left _ _ _ hint_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [simplexInner_const_mul_left]
    dsimp only [c]
    ring
  let g (β α : Fin (d + 1) → ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
    f y * (simplexBernsteinEval d α y * c β α)
  have hg_int (β : Fin (d + 1) → ℕ) :
      ∀ α ∈ MvPolynomial.simplexIndex d n,
        IntegrableOn (g β α) (TauCeti.fullSimplex d) volume := fun α _ ↦ by
    have hcont : Continuous fun y ↦ simplexBernsteinEval d α y * c β α :=
      (continuous_simplexBernsteinEval d α).mul continuous_const
    exact hf.mul_continuousOn hcont.continuousOn hK
  have hg_outer : ∀ β ∈ MvPolynomial.simplexIndex d m,
      IntegrableOn (fun y ↦ ∑ α ∈ MvPolynomial.simplexIndex d n, g β α y)
        (TauCeti.fullSimplex d) volume := fun β _ ↦ by
    have heq : (fun y ↦ ∑ α ∈ MvPolynomial.simplexIndex d n, g β α y) =
        fun y ↦ f y * ∑ α ∈ MvPolynomial.simplexIndex d n, simplexBernsteinEval d α y * c β α := by
      ext y; simp [g, Finset.mul_sum]
    rw [heq]
    exact hf.mul_continuousOn
      (continuous_finsetSum _ fun α _ ↦
        (continuous_simplexBernsteinEval d α).mul continuous_const).continuousOn hK
  have hrhs_exp : ∀ y : EuclideanSpace ℝ (Fin d),
      f y * simplexDurrmeyerCompKernel d m n x y =
        ∑ β ∈ MvPolynomial.simplexIndex d m, ∑ α ∈ MvPolynomial.simplexIndex d n, g β α y := by
    intro y
    rw [simplexDurrmeyerCompKernel_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    dsimp only [g, c]
    ring
  rw [hlhs]
  simp_rw [hrhs_exp]
  rw [integral_finsetSum _ hg_outer]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [integral_finsetSum _ (hg_int β)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hmul : ∀ y : EuclideanSpace ℝ (Fin d),
      g β α y = (f y * simplexBernsteinEval d α y) * c β α := fun y ↦ (mul_assoc _ _ _).symm
  simp_rw [hmul]
  rw [integral_mul_const, ← simplexInner_def]

/-- Composition kernel representation $((M_m \circ M_n) f)(x) =
\int_{\mathbb{S}^d} f(y) K_{m,n}(x, y)\,\mathrm{d}y$ for $f \in L^p(\mathbb{S}^d)$ with
$1 \le p \le \infty$. -/
theorem simplexDurrmeyerOp_comp_apply_of_memLp {d m n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f p (volume.restrict (TauCeti.fullSimplex d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerOp d m (simplexDurrmeyerOp d n f) x =
      ∫ y in TauCeti.fullSimplex d, f y * simplexDurrmeyerCompKernel d m n x y :=
  simplexDurrmeyerOp_comp_apply (integrableOn_fullSimplex_of_memLp hp hf) x

/-- Composition kernel representation $((M_m \circ M_n) f)(x) =
\int_{\mathbb{S}^d} f(y) K_{m,n}(x, y)\,\mathrm{d}y$ for $f \in C(\mathbb{S}^d)$. -/
theorem simplexDurrmeyerOp_comp_apply_of_continuousOn {d m n : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (TauCeti.fullSimplex d))
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerOp d m (simplexDurrmeyerOp d n f) x =
      ∫ y in TauCeti.fullSimplex d, f y * simplexDurrmeyerCompKernel d m n x y :=
  simplexDurrmeyerOp_comp_apply (integrableOn_fullSimplex_of_continuousOn hf) x

/-! ### Part 2: Intermediate proof identities of Section 3 -/

private lemma cast_multinomial_eq_div {k : ℕ} (γ : Fin k → ℕ) :
    (Nat.multinomial Finset.univ γ : ℝ) =
      ((∑ i, γ i).factorial : ℝ) / (∏ i, (γ i).factorial : ℝ) := by
  have hne : (∏ i, (γ i).factorial : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff hne, mul_comm]
  exact_mod_cast Nat.multinomial_spec Finset.univ γ

/-- Factorial double-sum reduction of `simplexDurrmeyerCompKernel` expanding the normalization
factors $\langle \mathbf{1}, B_\alpha \rangle$, $\langle \mathbf{1}, B_\beta \rangle$, and
$\langle B_\alpha, B_\beta \rangle$. -/
theorem simplexDurrmeyerCompKernel_eq_double_sum_factorial (d m n : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerCompKernel d m n x y =
      (((m + d).factorial * (n + d).factorial : ℝ) / ((m + n + d).factorial : ℝ)) *
        ∑ β ∈ MvPolynomial.simplexIndex d m,
          (1 / (∏ i, (β i).factorial : ℝ)) * simplexBernsteinEval d β x *
            ∑ α ∈ MvPolynomial.simplexIndex d n,
              simplexBernsteinEval d α y *
                ((∏ i, (α i + β i).factorial : ℝ) / (∏ i, (α i).factorial : ℝ)) := by
  rw [simplexDurrmeyerCompKernel_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hβsum : ∑ i, β i = m := MvPolynomial.mem_simplexIndex_iff.mp hβ
  have hαsum : ∑ i, α i = n := MvPolynomial.mem_simplexIndex_iff.mp hα
  have hαβsum : ∑ i, (α + β) i = m + n := by
    change ∑ i, (α i + β i) = m + n
    rw [Finset.sum_add_distrib, hαsum, hβsum, add_comm]
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmn_ne : ((m + n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmd_ne : ((m + d).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnd_ne : ((n + d).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmnd_ne : ((m + n + d).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpα_ne : (∏ i, (α i).factorial : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpβ_ne : (∏ i, (β i).factorial : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpαβ_ne : (∏ i, (α i + β i).factorial : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [simplexInner_simplexBernsteinEval, simplexInner_one_simplexBernsteinEval,
    simplexInner_one_simplexBernsteinEval, simplexInner_one_simplexBernsteinEval,
    cast_multinomial_eq_div α, cast_multinomial_eq_div β, cast_multinomial_eq_div (α + β),
    hαsum, hβsum, hαβsum]
  change simplexBernsteinEval d α y * simplexBernsteinEval d β x * _ *
      (((n.factorial : ℝ) / (∏ i, (α i).factorial : ℝ) *
        ((m.factorial : ℝ) / (∏ i, (β i).factorial : ℝ)) /
        (((m + n).factorial : ℝ) / (∏ i, (α i + β i).factorial : ℝ))) * _) = _
  field_simp [hm_ne, hn_ne, hmn_ne, hmd_ne, hnd_ne, hmnd_ne, hpα_ne, hpβ_ne, hpαβ_ne]

/-- Outer-sum multinomial shift identity over $\beta \in \Lambda_m^d$ with $\beta \ge \ell$:
$\sum_{|\beta| = m,\, \beta \ge \ell} \binom{m - |\ell|}{\beta - \ell} \mathbf{x}^\beta =
\mathbf{x}^\ell$ for all $|\ell| \le m$ and $x \in \mathbb{R}^d$. -/
theorem sum_multinomial_sub_mul_pow {d m : ℕ} {l : Fin (d + 1) → ℕ}
    (hl : ∑ i, l i ≤ m) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ β ∈ (MvPolynomial.simplexIndex d m).filter (fun β ↦ ∀ i, l i ≤ β i),
      (Nat.multinomial Finset.univ (fun i ↦ β i - l i) : ℝ) *
        (∏ i, barycentricCoords x i ^ β i) =
      ∏ i, barycentricCoords x i ^ l i := by
  have hbij :
      ∑ β ∈ (MvPolynomial.simplexIndex d m).filter (fun β ↦ ∀ i, l i ≤ β i),
          (Nat.multinomial Finset.univ (fun i ↦ β i - l i) : ℝ) *
            (∏ i, barycentricCoords x i ^ β i) =
        ∑ γ ∈ MvPolynomial.simplexIndex d (m - ∑ i, l i),
          (∏ i, barycentricCoords x i ^ l i) * simplexBernsteinEval d γ x := by
    refine Finset.sum_bij (fun β _ ↦ fun i ↦ β i - l i) ?_ ?_ ?_ ?_
    · intro β hβ
      rcases Finset.mem_filter.mp hβ with ⟨hβm, hβl⟩
      have hβsum := MvPolynomial.mem_simplexIndex_iff.mp hβm
      rw [MvPolynomial.mem_simplexIndex_iff]
      have hadd : (∑ i, (β i - l i)) + ∑ i, l i = m := by
        rw [← Finset.sum_add_distrib]
        have hcongr : ∑ i, (β i - l i + l i) = ∑ i, β i :=
          Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hβl i)
        rw [hcongr, hβsum]
      omega
    · intro β₁ hβ₁ β₂ hβ₂ heq
      ext i
      have hi := congrFun heq i
      have h1 := (Finset.mem_filter.mp hβ₁).2 i
      have h2 := (Finset.mem_filter.mp hβ₂).2 i
      omega
    · intro γ hγ
      have hγsum := MvPolynomial.mem_simplexIndex_iff.mp hγ
      refine ⟨fun i ↦ γ i + l i, Finset.mem_filter.mpr ⟨?_, fun i ↦ Nat.le_add_left _ _⟩, ?_⟩
      · rw [MvPolynomial.mem_simplexIndex_iff, Finset.sum_add_distrib, hγsum,
          Nat.sub_add_cancel hl]
      · ext i; exact Nat.add_sub_cancel _ _
    · intro β hβ
      have hβl := (Finset.mem_filter.mp hβ).2
      have hpow : (∏ i, barycentricCoords x i ^ β i) =
          (∏ i, barycentricCoords x i ^ l i) *
            (∏ i, barycentricCoords x i ^ (β i - l i)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← pow_add, Nat.add_sub_of_le (hβl i)]
      rw [hpow, simplexBernsteinEval_def]
      ring
  rw [hbij, ← Finset.mul_sum, sum_simplexBernsteinEval, mul_one]

/-- Unrestricted integer-multinomial shift identity
$\sum_{|\beta| = m} \binom{m - |\ell|}{\beta - \ell} \mathbf{x}^\beta = \mathbf{x}^\ell$ using
`intMultinomial` over all $\beta \in \Lambda_m^d$ for $|\ell| \le m$ and $x \in \mathbb{R}^d$. -/
theorem sum_intMultinomial_sub_mul_pow {d m : ℕ} {l : Fin (d + 1) → ℕ}
    (hl : ∑ i, l i ≤ m) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ β ∈ MvPolynomial.simplexIndex d m,
      (intMultinomial (fun i ↦ (β i : ℤ) - (l i : ℤ)) : ℝ) *
        (∏ i, barycentricCoords x i ^ β i) =
      ∏ i, barycentricCoords x i ^ l i := by
  rw [← sum_multinomial_sub_mul_pow hl x]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun β hβ hnot ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun β hβ ↦ ?_)
  · have hlt : ∃ i, (β i : ℤ) - (l i : ℤ) < 0 := by
      simp only [Finset.mem_filter, hβ, true_and, not_forall, not_le] at hnot
      rcases hnot with ⟨i, hi⟩
      exact ⟨i, by omega⟩
    rw [intMultinomial_of_exists_neg hlt, Nat.cast_zero, zero_mul]
  · have hle := (Finset.mem_filter.mp hβ).2
    rw [intMultinomial_sub_of_le hle]
    rfl

private lemma multinomial_mul_prod_choose_eq {d r : ℕ} {γ l : Fin (d + 1) → ℕ}
    (hγr : ∑ i, γ i = r) (hle : ∀ i, l i ≤ γ i) :
    Nat.multinomial Finset.univ γ * ∏ i, (γ i).choose (l i) =
      r.choose (∑ i, l i) * Nat.multinomial Finset.univ l *
        Nat.multinomial Finset.univ (fun i ↦ γ i - l i) := by
  have hlr : ∑ i, l i ≤ r := hγr ▸ Finset.sum_le_sum fun i _ ↦ hle i
  have hsub_sum : ∑ i, (γ i - l i) = r - ∑ i, l i := by
    have hadd : (∑ i, (γ i - l i)) + ∑ i, l i = r := by
      rw [← Finset.sum_add_distrib]
      have hcongr : ∑ i, (γ i - l i + l i) = ∑ i, γ i :=
        Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
      rw [hcongr, hγr]
    omega
  have hpos : 0 < (∏ i, (l i).factorial) * ∏ i, (γ i - l i).factorial :=
    mul_pos (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
      (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
  apply (Nat.mul_right_inj hpos.ne').mp
  have hlhs : ((∏ i, (l i).factorial) * ∏ i, (γ i - l i).factorial) *
      (Nat.multinomial Finset.univ γ * ∏ i, (γ i).choose (l i)) = r.factorial := by
    have hprod : (∏ i, (γ i).choose (l i)) *
        ((∏ i, (l i).factorial) * ∏ i, (γ i - l i).factorial) =
        ∏ i, (γ i).factorial := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial (hle i)
    calc ((∏ i, (l i).factorial) * ∏ i, (γ i - l i).factorial) *
          (Nat.multinomial Finset.univ γ * ∏ i, (γ i).choose (l i))
        = ((∏ i, (γ i).choose (l i)) *
            ((∏ i, (l i).factorial) * ∏ i, (γ i - l i).factorial)) *
            Nat.multinomial Finset.univ γ := by ring
      _ = (∏ i, (γ i).factorial) * Nat.multinomial Finset.univ γ := by rw [hprod]
      _ = r.factorial := by rw [Nat.multinomial_spec, hγr]
  have hrhs : ((∏ i, (l i).factorial) * ∏ i, (γ i - l i).factorial) *
      (r.choose (∑ i, l i) * Nat.multinomial Finset.univ l *
        Nat.multinomial Finset.univ (fun i ↦ γ i - l i)) = r.factorial := by
    calc ((∏ i, (l i).factorial) * ∏ i, (γ i - l i).factorial) *
          (r.choose (∑ i, l i) * Nat.multinomial Finset.univ l *
            Nat.multinomial Finset.univ (fun i ↦ γ i - l i))
        = r.choose (∑ i, l i) *
            ((∏ i, (l i).factorial) * Nat.multinomial Finset.univ l) *
            ((∏ i, (γ i - l i).factorial) *
              Nat.multinomial Finset.univ (fun i ↦ γ i - l i)) := by ring
      _ = r.choose (∑ i, l i) * (∑ i, l i).factorial * (r - ∑ i, l i).factorial := by
          rw [Nat.multinomial_spec, Nat.multinomial_spec, hsub_sum]
      _ = r.factorial := Nat.choose_mul_factorial_mul_factorial hlr
  exact hlhs.trans hrhs.symm

/-- Binomial-moment contraction identity
$\sum_{|\gamma| = r} B_\gamma(z) \prod_{\nu=0}^d \binom{\gamma_\nu}{\ell_\nu} =
\binom{r}{|\ell|} B_\ell(z)$ on $\mathbb{R}^d$. -/
theorem sum_simplexBernsteinEval_mul_prod_choose (d r : ℕ) (l : Fin (d + 1) → ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∑ γ ∈ MvPolynomial.simplexIndex d r,
        simplexBernsteinEval d γ z * (∏ i, ((γ i).choose (l i) : ℝ)) =
      (r.choose (∑ i, l i) : ℝ) * simplexBernsteinEval d l z := by
  by_cases hlr : ∑ i, l i ≤ r
  · have hsub :
        ∑ γ ∈ MvPolynomial.simplexIndex d r,
            simplexBernsteinEval d γ z * (∏ i, ((γ i).choose (l i) : ℝ)) =
          ∑ γ ∈ (MvPolynomial.simplexIndex d r).filter (fun γ ↦ ∀ i, l i ≤ γ i),
            simplexBernsteinEval d γ z * (∏ i, ((γ i).choose (l i) : ℝ)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun γ hγ hnot ↦ ?_
      simp only [Finset.mem_filter, hγ, true_and, not_forall, not_le] at hnot
      rcases hnot with ⟨i, hi⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      simp [Nat.choose_eq_zero_of_lt hi]
    rw [hsub]
    have hterm : ∀ γ ∈ (MvPolynomial.simplexIndex d r).filter (fun γ ↦ ∀ i, l i ≤ γ i),
        simplexBernsteinEval d γ z * (∏ i, ((γ i).choose (l i) : ℝ)) =
          ((r.choose (∑ i, l i) : ℝ) * (Nat.multinomial Finset.univ l : ℝ)) *
            ((Nat.multinomial Finset.univ (fun i ↦ γ i - l i) : ℝ) *
              ∏ i, barycentricCoords z i ^ γ i) := by
      intro γ hγ
      rcases Finset.mem_filter.mp hγ with ⟨hγr, hle⟩
      have hcomb := congrArg (Nat.cast (R := ℝ))
        (multinomial_mul_prod_choose_eq (MvPolynomial.mem_simplexIndex_iff.mp hγr) hle)
      push_cast at hcomb
      rw [simplexBernsteinEval_def]
      calc (Nat.multinomial Finset.univ γ : ℝ) * (∏ i, barycentricCoords z i ^ γ i) *
            (∏ i, ((γ i).choose (l i) : ℝ))
          = ((Nat.multinomial Finset.univ γ : ℝ) * ∏ i, ((γ i).choose (l i) : ℝ)) *
              ∏ i, barycentricCoords z i ^ γ i := by ring
        _ = ((r.choose (∑ i, l i) : ℝ) * (Nat.multinomial Finset.univ l : ℝ)) *
              ((Nat.multinomial Finset.univ (fun i ↦ γ i - l i) : ℝ) *
                ∏ i, barycentricCoords z i ^ γ i) := by rw [hcomb]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_multinomial_sub_mul_pow hlr z,
      mul_assoc, ← simplexBernsteinEval_def]
  · have hlt : r < ∑ i, l i := Nat.lt_of_not_ge hlr
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    have hγsum := MvPolynomial.mem_simplexIndex_iff.mp hγ
    have hex : ∃ i, γ i < l i := by
      by_contra! hall
      have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hall i
      omega
    rcases hex with ⟨i, hi⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    simp [Nat.choose_eq_zero_of_lt hi]

private lemma factorial_add_div_factorial_eq_sum (a b : ℕ) :
    ((a + b).factorial : ℝ) / (a.factorial : ℝ) =
      ∑ k ∈ Finset.range (b + 1),
        (b.factorial : ℝ) * (b.choose k : ℝ) * (a.choose k : ℝ) := by
  have ha_ne : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch_fac : ((a + b).factorial : ℝ) / (a.factorial : ℝ) =
      (b.factorial : ℝ) * ((a + b).choose b : ℝ) := by
    rw [div_eq_iff ha_ne]
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left b a)
    rw [Nat.add_sub_cancel_right] at hnat
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hcast
    linarith
  have hvand : (a + b).choose b =
      ∑ k ∈ Finset.range (b + 1), b.choose k * a.choose k := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hk), mul_comm]
  rw [hch_fac, hvand, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring

/-- Inner-sum identity expanding $\sum_{|\alpha| = n} B_\alpha(y) \frac{(\alpha + \beta)!}{\alpha!}$
over $\ell \le \beta$ in terms of falling factorials $n^{\underline{|\ell|}}$, Bernstein basis
polynomials $B_\ell(y)$, and coordinatewise binomial coefficients $\binom{\beta_\nu}{\ell_\nu}$. -/
theorem sum_simplexBernsteinEval_mul_factorial_div (d n : ℕ) (β : Fin (d + 1) → ℕ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∑ α ∈ MvPolynomial.simplexIndex d n,
        simplexBernsteinEval d α y *
          ((∏ i, (α i + β i).factorial : ℝ) / (∏ i, (α i).factorial : ℝ)) =
      ∑ l ∈ Fintype.piFinset (fun i ↦ Finset.range (β i + 1)),
        (n.descFactorial (∑ i, l i) : ℝ) * (1 / ((∑ i, l i).factorial : ℝ)) *
          simplexBernsteinEval d l y * (∏ i, (β i).factorial : ℝ) *
          ∏ i, ((β i).choose (l i) : ℝ) := by
  have hprod (α : Fin (d + 1) → ℕ) :
      ((∏ i, (α i + β i).factorial : ℝ) / (∏ i, (α i).factorial : ℝ)) =
        ∑ l ∈ Fintype.piFinset (fun i ↦ Finset.range (β i + 1)),
          ((∏ i, (β i).factorial : ℝ) * ∏ i, ((β i).choose (l i) : ℝ)) *
            ∏ i, ((α i).choose (l i) : ℝ) := by
    rw [← Finset.prod_div_distrib]
    simp_rw [factorial_add_div_factorial_eq_sum]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp_rw [hprod, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hpull :
      ∑ α ∈ MvPolynomial.simplexIndex d n,
          simplexBernsteinEval d α y *
            (((∏ i, (β i).factorial : ℝ) * ∏ i, ((β i).choose (l i) : ℝ)) *
              ∏ i, ((α i).choose (l i) : ℝ)) =
        ((∏ i, (β i).factorial : ℝ) * ∏ i, ((β i).choose (l i) : ℝ)) *
          ∑ α ∈ MvPolynomial.simplexIndex d n,
            simplexBernsteinEval d α y * ∏ i, ((α i).choose (l i) : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hdesc : (n.descFactorial (∑ i, l i) : ℝ) * (1 / ((∑ i, l i).factorial : ℝ)) =
      (n.choose (∑ i, l i) : ℝ) := by
    have hfac_ne : ((∑ i, l i).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp [hfac_ne]
  rw [hpull, sum_simplexBernsteinEval_mul_prod_choose, hdesc]
  ring

/-- Explicit counterexample evaluation on the standard simplex $\mathbb{S}^1$ for $d = 1$, $m = 2$,
$\ell = 0$, and $x = (1/2)$: the literal display expression at lines 380–382 of
`AAHR-Kernel-representations-multivariate-arXiv.tex` (`arXiv:2512.17297`) evaluates to
$3/2 \ne 1$ due to the duplicate multinomial factor $\binom{m - |\ell|}{\beta}$. -/
theorem sum_multinomial_mul_simplexBernsteinEval_counterexample_val :
    let x : EuclideanSpace ℝ (Fin 1) := toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    x ∈ TauCeti.fullSimplex 1 ∧
      (∏ i : Fin 2, barycentricCoords x i ^ (0 : Fin 2 → ℕ) i) *
        ∑ β ∈ MvPolynomial.simplexIndex 1 (2 - ∑ i : Fin 2, (0 : Fin 2 → ℕ) i),
          (Nat.multinomial Finset.univ β : ℝ) * simplexBernsteinEval 1 β x = 3 / 2 := by
  intro x
  have hx0 : x 0 = 1 / 2 := rfl
  refine ⟨?_, ?_⟩
  · rw [TauCeti.mem_fullSimplex_iff, Fin.forall_fin_one, Fin.sum_univ_one, hx0]
    norm_num
  · have hbary : ∀ i : Fin 2, barycentricCoords x i = 1 / 2 := by
      intro i
      cases i using Fin.cases with
      | zero =>
        rw [barycentricCoords_zero, Fin.sum_univ_one, hx0]
        norm_num
      | succ j =>
        rw [Fin.eq_zero j, barycentricCoords_succ, hx0]
    have hidx : 2 - ∑ i : Fin 2, (0 : Fin 2 → ℕ) i = 2 := by simp
    have hpow0 : (∏ i : Fin 2, barycentricCoords x i ^ (0 : Fin 2 → ℕ) i) = 1 := by simp
    rw [hpow0, one_mul, hidx]
    have hbij :
        ∑ β ∈ MvPolynomial.simplexIndex 1 2,
            (Nat.multinomial Finset.univ β : ℝ) * simplexBernsteinEval 1 β x =
          ∑ k ∈ Finset.range 3,
            ((Nat.multinomial Finset.univ (![2 - k, k] : Fin 2 → ℕ) : ℝ) ^ 2) *
              (1 / 4 : ℝ) := by
      refine (Finset.sum_bij (fun k _ ↦ (![2 - k, k] : Fin 2 → ℕ)) ?_ ?_ ?_ ?_).symm
      · intro k hk
        have hk3 : k < 3 := Finset.mem_range.mp hk
        rw [MvPolynomial.mem_simplexIndex_iff, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        omega
      · intro k₁ _ k₂ _ heq
        simpa using congrFun heq 1
      · intro β hβ
        have hβsum : β 0 + β 1 = 2 := by
          simpa [Fin.sum_univ_two] using MvPolynomial.mem_simplexIndex_iff.mp hβ
        refine ⟨β 1, Finset.mem_range.mpr (by omega), ?_⟩
        ext i
        cases i using Fin.cases with
        | zero =>
          simp only [Matrix.cons_val_zero]
          omega
        | succ j =>
          rw [Fin.eq_zero j]
          simp
      · intro k hk
        have hk3 : k < 3 := Finset.mem_range.mp hk
        rw [simplexBernsteinEval_def]
        have hprod : (∏ i : Fin 2, barycentricCoords x i ^ (![2 - k, k] : Fin 2 → ℕ) i) =
            (1 / 4 : ℝ) := by
          simp_rw [hbary, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, ← pow_add, show (2 - k) + k = 2 from by omega]
          norm_num
        rw [hprod]
        ring
    rw [hbij, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.reduceSub, cast_multinomial_eq_div, Fin.sum_univ_two,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num [Nat.factorial]

/-- Disproof of the literal display equation at lines 380–382 of
`AAHR-Kernel-representations-multivariate-arXiv.tex` (`arXiv:2512.17297`) under all standing
hypotheses ($0 < d$, $0 < m$, $|\ell| \le m$, $x \in \mathbb{S}^d$). The sharp repair omitting the
duplicate multinomial factor is proved in `sum_multinomial_sub_mul_pow`. -/
theorem not_forall_sum_multinomial_mul_simplexBernsteinEval_eq_pow :
    ¬ ∀ (d m : ℕ), 0 < d → 0 < m → ∀ (l : Fin (d + 1) → ℕ), ∑ i, l i ≤ m →
      ∀ x : EuclideanSpace ℝ (Fin d), x ∈ TauCeti.fullSimplex d →
        (∏ i, barycentricCoords x i ^ l i) *
          ∑ β ∈ MvPolynomial.simplexIndex d (m - ∑ i, l i),
            (Nat.multinomial Finset.univ β : ℝ) * simplexBernsteinEval d β x =
          ∏ i, barycentricCoords x i ^ l i := by
  intro h
  have hval := sum_multinomial_mul_simplexBernsteinEval_counterexample_val
  dsimp only at hval
  rcases hval with ⟨hx, heq⟩
  have h1 := h 1 2 Nat.one_pos Nat.zero_lt_two (0 : Fin 2 → ℕ) (by simp)
    (toLp 2 (fun _ ↦ (1 / 2 : ℝ))) hx
  have hpow : (∏ i : Fin 2, barycentricCoords (toLp 2 (fun _ ↦ (1 / 2 : ℝ))) i ^
      (0 : Fin 2 → ℕ) i) = 1 := by
    simp
  rw [heq, hpow] at h1
  norm_num at h1

end Papers.arxiv_2512_17297
