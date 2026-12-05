module

/- Source paper attribution (adapted work):
Markus Dannemüller and Tim Netzer, "Lifts of Operator Systems",
arXiv:2508.15348 (v1), https://arxiv.org/abs/2508.15348v1,
DOI: 10.4171/jncg/682.
Copyright © 2025 Markus Dannemüller and Tim Netzer.
Licensed under CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranty (see Section 5 of CC BY 4.0).
This Lean 4 formalization is an AI-generated adaptation of the source paper
and does not imply endorsement by the authors. -/

public import PaperLib.Analysis.OperatorSpace.AbstractOperatorSystem
public import PaperLib.Geometry.RealAlgebraic.SemialgebraicRegularity
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2508_15348.ChoiMatrixExample
public import Papers.arxiv_2508_15348.OperatorSystemLifts
public import Papers.arxiv_2508_15348.SohsObstruction

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Homogeneous Non-SOHS Matrix Polynomial Obstructions and Veronese Non-Lift

Formalizes the free spectrahedrop obstruction criterion and its Veronese / Choi–Hillar–Nie
application from Section 4 of Markus Dannemüller and Tim Netzer, *Lifts of Operator Systems*
(`arXiv:2508.15348v1`):

1. **Non-$P^d$-lift obstruction criterion**: if a cone
   `C = \overline{\mathrm{cc}}(q(\mathbb{R}^n))` is proper and there exists a homogeneous
   globally positive semidefinite matrix polynomial `H` in `\mathrm{span}_{\mathrm{Her}_t(\C)}(q)`
   that is not a sum of Hermitian squares and whose translates `x ↦ H(x - u)` all lie in that
   span, then `C^min` admits no `P^d`-lift for any `d`.
2. **Degree-`≤ 2` Veronese cone**: `veroneseCone = \overline{\mathrm{cc}}(\mathrm{im}(q)) ⊆ ℝ^{10}`
   is proper and its minimal operator system is not a free spectrahedrop of any size `d`, via the
   Choi–Hillar–Nie matrix polynomial.
3. **Domain and properness clarifications**: explicit witnesses showing
   that restricting `S` to a 10-point subset (`veroneseSimplexCone`) yields a `P^{10}`-realization,
   and that augmenting the Veronese basis with `x_0^3` (`veroneseWithCubeBasis`) breaks pointedness
   of `C` over `ℝ^3`.

## Main declarations

Inside `namespace Papers.arxiv_2508_15348.OperatorSystem`:

- **Non-$P^d$-lift obstruction**: `not_hasOpSysLift_minimalOpSys_of_homog_nonSohs`,
  `not_isFreeSpectrahedrop_minimalOpSys_of_homog_nonSohs`.
- **Veronese degree-$\le 2$ cone and Choi–Hillar–Nie non-lift**: `veroneseMap`, `veroneseCone`,
  `veroneseSimplexPts`, `linearIndependent_veroneseSimplexPts`, `isProperCone_veroneseCone`,
  `not_isFreeSpectrahedrop_minimalOpSys_veroneseCone`.
- **Domain and properness clarifications for the obstruction criterion**: `veroneseSimplexCone`,
  `isProperCone_veroneseSimplexCone`, `isFreeSpectrahedron_minimalOpSys_veroneseSimplexCone`,
  `veroneseWithCubeBasis`, `veroneseWithCubeMap`, `choiMatrixEval_sub_in_veroneseWithCubeSpan`,
  `not_isProperCone_veroneseWithCubeCone`.

## Source correspondence

Corresponds to `main.tex` (Section 4, `arXiv:2508.15348v1`):

- `\label{cor:obstruction}` (`lines 266–278`):
  `not_hasOpSysLift_minimalOpSys_of_homog_nonSohs` and
  `not_isFreeSpectrahedrop_minimalOpSys_of_homog_nonSohs`.
- Application to the Section 4 example (`lines 252–270`):
  `isProperCone_veroneseCone` and `not_isFreeSpectrahedrop_minimalOpSys_veroneseCone`.

## Formalization Notes

- In `\label{cor:obstruction}` (`line 267`), the set `S` in `C = \overline{\mathrm{cc}}(q(S))`
  is unbound (intended as `\mathbb{R}^n`, as used on `lines 273, 275`), and `C` must satisfy the
  standing properness assumption (`C.IsProperCone`) so `C^\mathrm{min}` is defined; for arbitrary
  `S` (e.g. the 10-point Veronese simplex `veroneseSimplexPts`) `C^\mathrm{min}` can admit a
  `P^{10}`-realization, and for `S = \mathbb{R}^3` adding `x^3` breaks pointedness.
- In `\label{cor:obstruction}` (`line 267`), `V_t = \mathrm{span}_{\mathrm{Her}_t(\mathbb{C})}`
  contains complex Hermitian polynomial matrices, so the ambient space is `Her_t(\mathbb{C}[x])`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2508_15348.OperatorSystem

open Set Function Matrix Filter OperatorSpace RealAlgebraic
open scoped ComplexOrder MatrixOrder TensorProduct Topology

/-! ### Section 1: Homogeneous Non-SOHS Matrix Polynomial Obstruction -/

section HomogObstruction

private lemma isHomogeneous_eval_real_smul {n k : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous k) (s : ℝ) (y : Fin n → ℝ) :
    MvPolynomial.eval (fun i ↦ ((s • y) i : ℂ)) P =
      (s : ℂ) ^ k * MvPolynomial.eval (fun i ↦ (y i : ℂ)) P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hdeg : ∑ x : Fin n, d x = k := by
    rw [← Finset.sum_subset (Finset.subset_univ d.support) fun i _ hi ↦
      Finsupp.notMem_support_iff.mp hi]
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP (MvPolynomial.mem_support_iff.mp hd)
  rw [hdeg]
  ring

private lemma isHomogeneous_eval_norm_le {n k : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Fin n → ℝ,
      ‖MvPolynomial.eval (fun i ↦ (y i : ℂ)) P‖ ≤ C * ‖y‖ ^ k := by
  refine ⟨∑ d ∈ P.support, ‖P.coeff d‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun y ↦ ?_⟩
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)), ‖(y i : ℂ) ^ d i‖ ≤ ‖y‖ ^ d i := fun i _ ↦ by
    rw [norm_pow, Complex.norm_real]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y i) _
  calc ∏ i : Fin n, ‖(y i : ℂ) ^ d i‖
      ≤ ∏ i : Fin n, ‖y‖ ^ d i := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hterm
    _ = ‖y‖ ^ (∑ i : Fin n, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ = ‖y‖ ^ k := by
        congr 1
        rw [← Finset.sum_subset (Finset.subset_univ d.support) fun i _ hi ↦
          Finsupp.notMem_support_iff.mp hi]
        simpa [Finsupp.weight_apply, Finsupp.sum] using hP (MvPolynomial.mem_support_iff.mp hd)

private lemma continuousMultilinearMap_eval_eq_mvPoly {n N : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ (Fin n → ℝ)) ℂ) :
    ∃ P : MvPolynomial (Fin n) ℂ,
      ∀ y : Fin n → ℝ, MvPolynomial.eval (fun i ↦ (y i : ℂ)) P = M (fun _ ↦ y) := by
  let P : MvPolynomial (Fin n) ℂ :=
    ∑ α : Fin N → Fin n,
      MvPolynomial.C (M fun j ↦ Pi.single (α j) (1 : ℝ)) * ∏ j : Fin N, MvPolynomial.X (α j)
  refine ⟨P, fun y ↦ ?_⟩
  have hy_eq : y = ∑ i : Fin n, y i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hy_eq]
  change _ = M.toMultilinearMap (fun _ ↦ ∑ i : Fin n, y i • Pi.single i (1 : ℝ))
  rw [M.toMultilinearMap.map_sum]
  simp only [P, map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hsmul := M.map_smul_univ (fun j ↦ y (α j)) (fun j ↦ Pi.single (α j) (1 : ℝ))
  change _ = M (fun j ↦ y (α j) • Pi.single (α j) (1 : ℝ))
  rw [hsmul, Complex.real_smul, Complex.ofReal_prod]
  ring

private lemma hasFPowerSeriesAt_apply_eq_zero_of_isBigO {n N : ℕ}
    {f : (Fin n → ℝ) → ℂ} {p : FormalMultilinearSeries ℝ (Fin n → ℝ) ℂ}
    (hp : HasFPowerSeriesAt f p 0) (hf : f =O[𝓝 (0 : Fin n → ℝ)] fun y ↦ ‖y‖ ^ N) :
    ∀ l < N, ∀ y : Fin n → ℝ, p l (fun _ ↦ y) = 0 := by
  intro l hl
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro y
    have hp_sum : p.partialSum (l + 1) = fun z ↦ p l (fun _ ↦ z) := by
      funext z
      refine Finset.sum_eq_single _ (fun b hb hbl ↦ ?_) (fun hmem ↦
        absurd (Finset.mem_range.mpr (Nat.lt_succ_self l)) hmem)
      have hbl' : b < l := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) hbl
      exact ih b hbl' (hbl'.trans hl) z
    have hrem : (fun z : Fin n → ℝ ↦ f z - p l (fun _ ↦ z)) =O[𝓝 0]
        fun z ↦ ‖z‖ ^ (l + 1) := by
      simpa [hp_sum, zero_add] using hp.isBigO_sub_partialSum_pow (l + 1)
    have hf_le : f =O[𝓝 (0 : Fin n → ℝ)] fun z ↦ ‖z‖ ^ (l + 1) := by
      refine hf.trans ?_
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℝ) one_pos] with z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hnorm : ‖‖z‖ ^ N‖ ≤ 1 * ‖‖z‖ ^ (l + 1)‖ := by
        simp only [norm_pow, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), one_mul]
        exact pow_le_pow_of_le_one (norm_nonneg z) hz.le (by omega)
      exact hnorm
    have hp_bigO : (fun z : Fin n → ℝ ↦ p l (fun _ ↦ z)) =O[𝓝 0] fun z ↦ ‖z‖ ^ (l + 1) := by
      simpa using hf_le.sub hrem
    exact hp_bigO.continuousMultilinearMap_apply_eq_zero y

private lemma limit_homog_sohs_at_order {n K d t N : ℕ}
    (Q : Fin K → Fin d → Fin t → (Fin n → ℝ) → ℂ)
    (p : Fin K → Fin d → Fin t → FormalMultilinearSeries ℝ (Fin n → ℝ) ℂ)
    (hp : ∀ r a b, HasFPowerSeriesAt (Q r a b) (p r a b) 0)
    (hvan : ∀ r a b l, l < N → ∀ y : Fin n → ℝ, p r a b l (fun _ ↦ y) = 0)
    (H : Matrix (Fin t) (Fin t) (MvPolynomial (Fin n) ℂ))
    (hH_hom : ∀ i j, (H i j).IsHomogeneous (2 * N))
    (hH_eq : ∀ y : Fin n → ℝ, H.map (MvPolynomial.eval fun i ↦ (y i : ℂ)) =
      ∑ r : Fin K,
        (Matrix.of fun a b ↦ Q r a b y)ᴴ * (Matrix.of fun a b ↦ Q r a b y))
    (b₁ b₂ : Fin t) (y : Fin n → ℝ) :
    MvPolynomial.eval (fun i ↦ (y i : ℂ)) (H b₁ b₂) =
      ∑ r : Fin K, ∑ a : Fin d,
        star (p r a b₁ N (fun _ ↦ y)) * p r a b₂ N (fun _ ↦ y) := by
  let err : Fin K → Fin d → Fin t → ℝ → ℂ := fun r a b s ↦
    Q r a b (s • y) - (s : ℂ) ^ N * p r a b N (fun _ ↦ y)
  have herr_tendsto : ∀ r a b,
      Tendsto (fun s : ℝ ↦ (s : ℂ)⁻¹ ^ N * err r a b s) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    intro r a b
    have hrem : (fun z : Fin n → ℝ ↦ Q r a b z - p r a b N (fun _ ↦ z)) =O[𝓝 0]
        fun z ↦ ‖z‖ ^ (N + 1) := by
      have hp_sum : (p r a b).partialSum (N + 1) = fun z ↦ p r a b N (fun _ ↦ z) := by
        funext z
        refine Finset.sum_eq_single _ (fun l hl hln ↦ ?_) (fun hmem ↦
          absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) hmem)
        exact hvan r a b l (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hln) z
      simpa [hp_sum, zero_add] using (hp r a b).isBigO_sub_partialSum_pow (N + 1)
    have hline : Tendsto (fun s : ℝ ↦ s • y) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun s : ℝ ↦ s • y) by fun_prop).tendsto 0
    have hrem_s : (fun s : ℝ ↦ err r a b s) =O[𝓝 0] fun s ↦ |s| ^ (N + 1) := by
      have hcomp := hrem.comp_tendsto hline
      have hsmul_p : ∀ s : ℝ, p r a b N (fun _ ↦ s • y) = (s : ℂ) ^ N * p r a b N (fun _ ↦ y) :=
        fun s ↦ by
          have hs := (p r a b N).map_smul_univ (fun _ ↦ s) (fun _ ↦ y)
          simpa [Complex.real_smul] using hs
      have heq : (fun s : ℝ ↦ Q r a b (s • y) - p r a b N (fun _ ↦ s • y)) = err r a b := by
        ext s; simp only [err, hsmul_p s]
      change (fun s : ℝ ↦ Q r a b (s • y) - p r a b N (fun _ ↦ s • y)) =O[𝓝 0]
        (fun s ↦ ‖s • y‖ ^ (N + 1)) at hcomp
      rw [heq] at hcomp
      refine hcomp.trans ?_
      refine Asymptotics.IsBigO.of_bound (‖y‖ ^ (N + 1)) (Eventually.of_forall fun s ↦ ?_)
      simp only [norm_pow, Real.norm_eq_abs, abs_abs, norm_smul, mul_pow]
      rw [mul_comm, abs_of_nonneg (by positivity)]
    have hrem_w : (fun s : ℝ ↦ err r a b s) =O[𝓝[≠] 0] fun s ↦ |s| ^ (N + 1) :=
      hrem_s.mono nhdsWithin_le_nhds
    have hdiv : (fun s : ℝ ↦ (s : ℂ)⁻¹ ^ N * err r a b s) =O[𝓝[≠] 0] fun s : ℝ ↦ s := by
      obtain ⟨C, hC⟩ := hrem_w.bound
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [hC, self_mem_nhdsWithin] with s hs hne
      simp only [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs] at hs ⊢
      have hs0 : |s| ≠ 0 := abs_ne_zero.mpr hne
      rw [abs_abs, pow_succ] at hs
      rw [inv_pow]
      calc (|s| ^ N)⁻¹ * ‖err r a b s‖
          ≤ (|s| ^ N)⁻¹ * (C * (|s| ^ N * |s|)) := by gcongr
        _ = ((|s| ^ N)⁻¹ * |s| ^ N) * (C * |s|) := by ring
        _ = C * |s| := by rw [inv_mul_cancel₀ (pow_ne_zero N hs0), one_mul]
    exact hdiv.trans_tendsto (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt)
  have hquot_eq : ∀ᶠ s : ℝ in 𝓝[≠] 0,
      MvPolynomial.eval (fun i ↦ (y i : ℂ)) (H b₁ b₂) =
        ∑ r : Fin K, ∑ a : Fin d,
          star (p r a b₁ N (fun _ ↦ y) + (s : ℂ)⁻¹ ^ N * err r a b₁ s) *
            (p r a b₂ N (fun _ ↦ y) + (s : ℂ)⁻¹ ^ N * err r a b₂ s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    have hscal := isHomogeneous_eval_real_smul (hH_hom b₁ b₂) s y
    have hH_s := congrFun (congrFun (hH_eq (s • y)) b₁) b₂
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply] at hH_s
    have hs2N : ((s : ℂ) ^ (2 * N))⁻¹ = (s : ℂ)⁻¹ ^ N * star ((s : ℂ)⁻¹ ^ N) := by
      have hstar : star ((s : ℂ)⁻¹ ^ N) = (s : ℂ)⁻¹ ^ N := by
        norm_cast; simp
      rw [hstar, ← inv_pow, ← pow_add, show N + N = 2 * N by omega]
    have hLHS : MvPolynomial.eval (fun i ↦ (y i : ℂ)) (H b₁ b₂) =
        ((s : ℂ) ^ (2 * N))⁻¹ * MvPolynomial.eval (fun i ↦ ((s • y) i : ℂ)) (H b₁ b₂) := by
      rw [hscal, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hsC), one_mul]
    rw [hLHS, hH_s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hq : ∀ b, p r a b N (fun _ ↦ y) + (s : ℂ)⁻¹ ^ N * err r a b s =
        (s : ℂ)⁻¹ ^ N * Q r a b (s • y) := fun b ↦ by
      dsimp only [err]
      rw [mul_sub, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero N hsC), one_mul]
      ring
    rw [hq b₁, hq b₂, star_mul']
    rw [hs2N]; ring
  have htend_rhs : Tendsto (fun s : ℝ ↦ ∑ r : Fin K, ∑ a : Fin d,
        star (p r a b₁ N (fun _ ↦ y) + (s : ℂ)⁻¹ ^ N * err r a b₁ s) *
          (p r a b₂ N (fun _ ↦ y) + (s : ℂ)⁻¹ ^ N * err r a b₂ s))
      (𝓝[≠] 0)
      (𝓝 (∑ r : Fin K, ∑ a : Fin d,
        star (p r a b₁ N (fun _ ↦ y)) * p r a b₂ N (fun _ ↦ y))) := by
    refine tendsto_finsetSum _ fun r _ ↦ tendsto_finsetSum _ fun a _ ↦ ?_
    have h1 : Tendsto (fun s : ℝ ↦ p r a b₁ N (fun _ ↦ y) + (s : ℂ)⁻¹ ^ N * err r a b₁ s)
        (𝓝[≠] 0) (𝓝 (p r a b₁ N (fun _ ↦ y) + 0)) :=
      tendsto_const_nhds.add (herr_tendsto r a b₁)
    have h2 : Tendsto (fun s : ℝ ↦ p r a b₂ N (fun _ ↦ y) + (s : ℂ)⁻¹ ^ N * err r a b₂ s)
        (𝓝[≠] 0) (𝓝 (p r a b₂ N (fun _ ↦ y) + 0)) :=
      tendsto_const_nhds.add (herr_tendsto r a b₂)
    simpa using (continuous_star.tendsto _ |>.comp h1).mul h2
  have htend_lhs : Tendsto (fun _ : ℝ ↦ MvPolynomial.eval (fun i ↦ (y i : ℂ)) (H b₁ b₂))
      (𝓝[≠] 0) (𝓝 (MvPolynomial.eval (fun i ↦ (y i : ℂ)) (H b₁ b₂))) := tendsto_const_nhds
  exact tendsto_nhds_unique htend_lhs (htend_rhs.congr' (hquot_eq.mono fun _ h ↦ h.symm))

/-- **Obstruction to `P^d`-lifts via homogeneous non-SOHS matrix polynomials:**
Let `q : Fin m → MvPolynomial (Fin n) ℝ`, `qMap a j = q_j(a)`, and
`C = \overline{\mathrm{cc}}(q(\mathbb{R}^n))` be a proper cone. If for some `t, k` there exists
a homogeneous degree-`k` matrix polynomial `H` which is globally positive semidefinite on
`ℝ^n`, is not a sum of Hermitian squares, and whose translates `x ↦ H(x - u)` all lie in
`\mathrm{span}_{\mathrm{Her}_t(\mathbb{C})}(q_1, \dots, q_m)`, then `C^min` admits no
`matrixOpSys d`-lift for any `d : ℕ`. -/
theorem not_hasOpSysLift_minimalOpSys_of_homog_nonSohs
    {n m : ℕ} (q : Fin m → MvPolynomial (Fin n) ℝ)
    (hC : PointedCone.IsProperCone ((PointedCone.hull ℝ
      (Set.range (fun a : Fin n → ℝ ↦
        fun j : Fin m ↦ MvPolynomial.eval a (q j)))).topologicalClosure))
    {t k : ℕ} (H : Matrix (Fin t) (Fin t) (MvPolynomial (Fin n) ℂ))
    (hH_hom : ∀ i j, (H i j).IsHomogeneous k)
    (hH_psd : ∀ a : Fin n → ℝ,
      (H.map (MvPolynomial.eval fun i ↦ (a i : ℂ))).PosSemidef)
    (hH_not_sos : ¬ IsSumOfHermitianSquares H)
    (hH_trans : ∀ u : Fin n → ℝ, ∃ A : Fin m → HermitianMat t, ∀ a : Fin n → ℝ,
      H.map (MvPolynomial.eval fun i ↦ ((a i - u i : ℝ) : ℂ)) =
        ∑ j : Fin m, ((MvPolynomial.eval a (q j) : ℝ) : ℂ) • (A j).val) :
    ∀ d : ℕ, ¬ HasOpSysLift (minimalOpSys
      (PointedCone.hull ℝ (Set.range
        (fun a : Fin n → ℝ ↦ fun j : Fin m ↦ MvPolynomial.eval a (q j)))).topologicalClosure
      hC) (matrixOpSys d) := by
  classical
  let qMap : (Fin n → ℝ) → (Fin m → ℝ) := fun a j ↦ MvPolynomial.eval a (q j)
  let C : PointedCone ℝ (Fin m → ℝ) := (PointedCone.hull ℝ (Set.range qMap)).topologicalClosure
  have hk_even : k % 2 = 0 := by
    by_contra hodd
    have hk_mod : k % 2 = 1 := by omega
    have hzero : ∀ y : Fin n → ℝ, H.map (MvPolynomial.eval fun i ↦ (y i : ℂ)) = 0 := fun y ↦ by
      have hneg : H.map (MvPolynomial.eval fun i ↦ ((-y) i : ℂ)) =
          - H.map (MvPolynomial.eval fun i ↦ (y i : ℂ)) := by
        ext i j
        have heval := isHomogeneous_eval_real_smul (hH_hom i j) (-1) y
        have hneg_y : (-1 : ℝ) • y = -y := by ext l; simp
        rw [hneg_y, Complex.ofReal_neg, Complex.ofReal_one,
          Odd.neg_one_pow (Nat.odd_iff.mpr hk_mod), neg_one_mul] at heval
        simpa [Matrix.map_apply] using heval
      have h1 : (H.map (MvPolynomial.eval fun i ↦ (y i : ℂ))).IsHermitian :=
        (hH_psd y).isHermitian
      let M : HermitianMat t := ⟨H.map (MvPolynomial.eval fun i ↦ (y i : ℂ)),
        selfAdjoint.mem_iff.mpr (Matrix.isHermitian_iff_isSelfAdjoint.mp h1)⟩
      have hM_psd : M ∈ Matrix.psdCone t := hH_psd y
      have hMn_psd : -M ∈ Matrix.psdCone t := by
        change (-M.val).PosSemidef
        rw [← hneg]
        exact hH_psd (-y)
      exact congrArg Subtype.val ((isProperCone_psdCone t).1 M hM_psd hMn_psd)
    exact hH_not_sos ⟨0, 0, fun r ↦ r.elim0, fun y ↦ by simp [hzero y]⟩
  set N : ℕ := k / 2
  have hk_eq : k = 2 * N := by omega
  have hH_hom' : ∀ i j, (H i j).IsHomogeneous (2 * N) := hk_eq ▸ hH_hom
  intro d hlift
  obtain ⟨_, W, s, _, gen, hW_eq, _, _, hsemi, hsohs⟩ :=
    exists_ncSohs_of_hasOpSysLift_minimalOpSys C hC hlift
  let g : Fin s → (Fin n → ℝ) → ℝ := fun j x ↦ gen j (qMap x)
  have hg_semi : ∀ j : Fin s, TauCeti.IsSemialgebraicMap fun x (_ : Unit) ↦ g j x := fun j ↦ by
    have h1 := (hsemi m (LinearEquiv.refl ℝ (Fin m → ℝ)) j).1
    have heq : (fun x (_ : Unit) ↦ g j x) =
        fun x (_ : Unit) ↦ gen j ((LinearEquiv.refl ℝ (Fin m → ℝ)).symm (qMap x)) := rfl
    rw [heq]
    exact h1.comp_eval q
  obtain ⟨V, _, hV_ne, _, hV_reg⟩ :=
    RealAlgebraic.exists_open_nonempty_forall_analyticOnNhd hg_semi isOpen_univ ⟨0, Set.mem_univ _⟩
  obtain ⟨u, huV⟩ := hV_ne
  obtain ⟨A, hA_eq⟩ := hH_trans u
  let φ : (Fin m → ℝ) →ₗ[ℝ] HermitianMat t :=
    ∑ j : Fin m, (LinearMap.proj j).smulRight (A j)
  have hφ_psd : ∀ c ∈ C, (φ c).val.PosSemidef := by
    have hflc := finestLocallyConvexTopology_eq_of_finiteDimensional (V := Fin m → ℝ)
    have hcl : @closure (Fin m → ℝ) (TauCeti.finestLocallyConvexTopology (Fin m → ℝ))
        (PointedCone.hull ℝ (Set.range qMap) : Set (Fin m → ℝ)) = (C : Set (Fin m → ℝ)) := by
      rw [hflc]; rfl
    rw [forall_posSemidef_of_closure_hull hcl]
    rintro _ ⟨a, rfl⟩
    have hval : (φ (qMap a)).val = H.map (MvPolynomial.eval fun i ↦ ((a i - u i : ℝ) : ℂ)) := by
      rw [hA_eq a]
      simp only [φ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply, Complex.coe_smul]
      change (selfAdjoint (Matrix (Fin t) (Fin t) ℂ)).subtype
          (∑ j : Fin m, qMap a j • A j) = _
      rw [map_sum]; rfl
    rw [hval]
    exact hH_psd (a - u)
  obtain ⟨K, P, hP⟩ := hsohs t φ hφ_psd
  let Q : Fin K → Fin d → Fin t → (Fin n → ℝ) → ℂ := fun r a b y ↦
    (P r a b).1 ⟨qMap (u + y), subset_closure (PointedCone.subset_hull ⟨u + y, rfl⟩)⟩
  have hQ_span_ana : ∀ f ∈ Submodule.span ℂ (Set.range fun j (c : C) ↦ (gen j c.1 : ℂ)),
      AnalyticAt ℝ (fun y : Fin n → ℝ ↦
        f ⟨qMap (u + y), subset_closure (PointedCone.subset_hull ⟨u + y, rfl⟩)⟩) 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨j, rfl⟩ := h
      have hcomp : AnalyticAt ℝ (fun y : Fin n → ℝ ↦ g j (u + y)) 0 :=
        ((hV_reg j).2.1 u huV).comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
      exact Complex.ofRealCLM.analyticAt _ |>.comp hcomp
    | zero => exact analyticAt_const (v := (0 : ℂ))
    | add _ _ _ _ hu hv => exact hu.fun_add hv
    | smul c _ _ hu => exact analyticAt_const.fun_mul hu
  have hQ_ana : ∀ r a b, AnalyticAt ℝ (Q r a b) 0 := fun r a b ↦
    hQ_span_ana (P r a b).1 (hW_eq ▸ (P r a b).2)
  have hH_Q : ∀ y : Fin n → ℝ, H.map (MvPolynomial.eval fun i ↦ (y i : ℂ)) =
      ∑ r : Fin K,
        (Matrix.of fun a b ↦ Q r a b y)ᴴ * (Matrix.of fun a b ↦ Q r a b y) := fun y ↦ by
    have h1 := hP ⟨qMap (u + y), subset_closure (PointedCone.subset_hull ⟨u + y, rfl⟩)⟩
    have hval : (φ (qMap (u + y))).val = H.map (MvPolynomial.eval fun i ↦ (y i : ℂ)) := by
      have hsub : ∀ i, (u + y) i - u i = y i := fun i ↦ by simp
      have h2 := hA_eq (u + y)
      simp only [hsub] at h2
      rw [h2]
      simp only [φ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply, Complex.coe_smul]
      change (selfAdjoint (Matrix (Fin t) (Fin t) ℂ)).subtype
          (∑ j : Fin m, qMap (u + y) j • A j) = _
      rw [map_sum]; rfl
    rw [← hval, h1]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
  by_cases hN0 : N = 0
  · have hdeg0 : ∀ i j, (H i j).IsHomogeneous 0 := by simpa [hN0] using hH_hom'
    let P_const : Fin K → Matrix (Fin d) (Fin t) (MvPolynomial (Fin n) ℂ) := fun r ↦
      Matrix.of fun a b ↦ MvPolynomial.C (Q r a b 0)
    refine hH_not_sos ⟨K, d, P_const, fun y ↦ ?_⟩
    have hy0 : H.map (MvPolynomial.eval fun i ↦ (y i : ℂ)) =
        H.map (MvPolynomial.eval fun i ↦ (((0 : Fin n → ℝ) i : ℝ) : ℂ)) := by
      ext i j
      have hev := isHomogeneous_eval_real_smul (hdeg0 i j) 0 y
      simpa using hev.symm
    rw [hy0, hH_Q 0]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1 <;> ext a b <;> simp [P_const]
  · choose p hp using fun r a b ↦ hQ_ana r a b
    have hbigO : ∀ r a b, Q r a b =O[𝓝 (0 : Fin n → ℝ)] fun y ↦ ‖y‖ ^ N := fun r a b ↦ by
      obtain ⟨Cb, hCb, hHbd⟩ := isHomogeneous_eval_norm_le (hH_hom' b b)
      refine Asymptotics.IsBigO.of_bound (Real.sqrt Cb) (Eventually.of_forall fun y ↦ ?_)
      have hdiag := congrArg Complex.re (congrFun (congrFun (hH_Q y) b) b)
      simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Complex.re_sum] at hdiag
      have hterm_nn : ∀ r' ∈ Finset.univ,
          0 ≤ ∑ a' : Fin d, (star (Q r' a' b y) * Q r' a' b y).re := fun r' _ ↦
        Finset.sum_nonneg fun a' _ ↦ by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          exact sq_nonneg _
      have hr_le : (∑ a' : Fin d, (star (Q r a' b y) * Q r a' b y).re) ≤
          (MvPolynomial.eval (fun i ↦ (y i : ℂ)) (H b b)).re := by
        rw [hdiag]; exact Finset.single_le_sum hterm_nn (Finset.mem_univ r)
      have ha_le : ‖Q r a b y‖ ^ 2 ≤
          ∑ a' : Fin d, (star (Q r a' b y) * Q r a' b y).re := by
        refine Finset.single_le_sum (fun a' _ ↦ ?_) (Finset.mem_univ a) |>.trans_eq' ?_
        · rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          exact sq_nonneg _
        · rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hsq_le : ‖Q r a b y‖ ^ 2 ≤ Cb * ‖y‖ ^ (2 * N) :=
        ha_le.trans (hr_le.trans ((le_abs_self _).trans
          ((Complex.abs_re_le_norm _).trans (hHbd y))))
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      have hsq_rhs : (Real.sqrt Cb * ‖y‖ ^ N) ^ 2 = Cb * ‖y‖ ^ (2 * N) := by
        rw [mul_pow, Real.sq_sqrt hCb, ← pow_mul, mul_comm N 2]
      exact abs_le_of_sq_le_sq' (hsq_le.trans_eq hsq_rhs.symm)
        (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (norm_nonneg _) _)) |>.2
    have hvan : ∀ r a b l, l < N → ∀ y : Fin n → ℝ, p r a b l (fun _ ↦ y) = 0 := fun r a b ↦
      hasFPowerSeriesAt_apply_eq_zero_of_isBigO (hp r a b) (hbigO r a b)
    let P_poly : Fin K → Matrix (Fin d) (Fin t) (MvPolynomial (Fin n) ℂ) := fun r ↦
      Matrix.of fun a b ↦
        (continuousMultilinearMap_eval_eq_mvPoly (p r a b N)).choose
    have hP_eval : ∀ r a b y,
        MvPolynomial.eval (fun i ↦ (y i : ℂ)) (P_poly r a b) = p r a b N (fun _ ↦ y) :=
      fun r a b y ↦ (continuousMultilinearMap_eval_eq_mvPoly (p r a b N)).choose_spec y
    refine hH_not_sos ⟨K, d, P_poly, fun y ↦ ?_⟩
    ext b₁ b₂
    rw [Matrix.map_apply, limit_homog_sohs_at_order Q p hp hvan H hH_hom' hH_Q b₁ b₂ y]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      hP_eval]

/-- Corollary formulation using `OperatorSystem.IsFreeSpectrahedrop`. -/
theorem not_isFreeSpectrahedrop_minimalOpSys_of_homog_nonSohs
    {n m : ℕ} (q : Fin m → MvPolynomial (Fin n) ℝ)
    (hC : PointedCone.IsProperCone ((PointedCone.hull ℝ
      (Set.range (fun a : Fin n → ℝ ↦
        fun j : Fin m ↦ MvPolynomial.eval a (q j)))).topologicalClosure))
    {t k : ℕ} (H : Matrix (Fin t) (Fin t) (MvPolynomial (Fin n) ℂ))
    (hH_hom : ∀ i j, (H i j).IsHomogeneous k)
    (hH_psd : ∀ a : Fin n → ℝ,
      (H.map (MvPolynomial.eval fun i ↦ (a i : ℂ))).PosSemidef)
    (hH_not_sos : ¬ IsSumOfHermitianSquares H)
    (hH_trans : ∀ u : Fin n → ℝ, ∃ A : Fin m → HermitianMat t, ∀ a : Fin n → ℝ,
      H.map (MvPolynomial.eval fun i ↦ ((a i - u i : ℝ) : ℂ)) =
        ∑ j : Fin m, ((MvPolynomial.eval a (q j) : ℝ) : ℂ) • (A j).val) :
    ∀ d : ℕ, ¬ IsFreeSpectrahedrop (minimalOpSys
      (PointedCone.hull ℝ (Set.range
        (fun a : Fin n → ℝ ↦ fun j : Fin m ↦ MvPolynomial.eval a (q j)))).topologicalClosure
      hC) d :=
  not_hasOpSysLift_minimalOpSys_of_homog_nonSohs q hC H hH_hom hH_psd hH_not_sos hH_trans

end HomogObstruction

/-! ### Section 2: Veronese Degree-$\le 2$ Cone and Choi–Hillar–Nie Non-Lift -/

section VeroneseApplication

/-- The degree-$\le 2$ Veronese polynomial evaluation map `ℝ^3 → ℝ^{10}`. -/
def veroneseMap (a : Fin 3 → ℝ) (k : Fin 10) : ℝ :=
  MvPolynomial.eval a (veroneseDegTwoBasis k)

lemma veroneseMap_def (a : Fin 3 → ℝ) (k : Fin 10) :
    veroneseMap a k = MvPolynomial.eval a (veroneseDegTwoBasis k) := rfl

@[simp, grind =] lemma veroneseMap_apply (a : Fin 3 → ℝ) (k : Fin 10) :
    veroneseMap a k = MvPolynomial.eval a (veroneseDegTwoBasis k) := rfl

/-- The closed conic hull `veroneseCone = \overline{\mathrm{cc}}(\mathrm{im}(veroneseMap))` in
`Fin 10 → ℝ`. -/
def veroneseCone : PointedCone ℝ (Fin 10 → ℝ) :=
  (PointedCone.hull ℝ (Set.range veroneseMap)).topologicalClosure

lemma veroneseCone_def :
    veroneseCone = (PointedCone.hull ℝ (Set.range veroneseMap)).topologicalClosure := rfl

/-- Ten explicit points in `ℝ^3` whose Veronese images form a linear basis of `ℝ^{10}`. -/
def veroneseSimplexPts : Fin 10 → (Fin 3 → ℝ)
  | 0 => ![0, 0, 0] | 1 => ![1, 0, 0] | 2 => ![-1, 0, 0]
  | 3 => ![0, 1, 0] | 4 => ![0, -1, 0] | 5 => ![0, 0, 1]
  | 6 => ![0, 0, -1] | 7 => ![1, 1, 0] | 8 => ![1, 0, 1] | 9 => ![0, 1, 1]

lemma veroneseSimplexPts_def :
    veroneseSimplexPts = fun
      | (0 : Fin 10) => ![0, 0, 0] | 1 => ![1, 0, 0] | 2 => ![-1, 0, 0]
      | 3 => ![0, 1, 0] | 4 => ![0, -1, 0] | 5 => ![0, 0, 1]
      | 6 => ![0, 0, -1] | 7 => ![1, 1, 0] | 8 => ![1, 0, 1] | 9 => ![0, 1, 1] := rfl

/-- The Veronese images of `veroneseSimplexPts` are linearly independent in `Fin 10 → ℝ`. -/
theorem linearIndependent_veroneseSimplexPts :
    LinearIndependent ℝ (fun i : Fin 10 ↦ veroneseMap (veroneseSimplexPts i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : ∀ k : Fin 10, ∑ i : Fin 10, c i * veroneseMap (veroneseSimplexPts i) k = 0 :=
    fun k ↦ by
      have hk := congrFun hc k
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hk
  have h7 := hsum 7; have h8 := hsum 8; have h9 := hsum 9
  have h1 := hsum 1; have h4 := hsum 4; have h2 := hsum 2; have h5 := hsum 5
  have h3 := hsum 3; have h6 := hsum 6; have h0 := hsum 0
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, veroneseMap_apply,
    veroneseSimplexPts, veroneseDegTwoBasis_0, veroneseDegTwoBasis_1, veroneseDegTwoBasis_2,
    veroneseDegTwoBasis_3, veroneseDegTwoBasis_4, veroneseDegTwoBasis_5, veroneseDegTwoBasis_6,
    veroneseDegTwoBasis_7, veroneseDegTwoBasis_8, veroneseDegTwoBasis_9, map_one,
    MvPolynomial.eval_X, MvPolynomial.eval_pow, MvPolynomial.eval_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h7 h8 h9 h1 h4 h2 h5 h3 h6 h0
  norm_num at h7 h8 h9 h1 h4 h2 h5 h3 h6 h0
  intro i; fin_cases i <;> dsimp <;> linarith

private lemma abs_mul_abs_le_sq_add_sq (u v : ℝ) : |u| * |v| ≤ u ^ 2 + v ^ 2 := by
  rw [← abs_mul, abs_le]
  constructor <;> nlinarith [sq_nonneg (u - v), sq_nonneg (u + v)]

private lemma veronese_coord_abs_le (a : Fin 3 → ℝ) (k : Fin 10) :
    |veroneseMap a k| ≤
      veroneseMap a 0 + veroneseMap a 4 + veroneseMap a 5 + veroneseMap a 6 := by
  have h00 : veroneseMap a 0 = 1 := by simp
  have h4 : veroneseMap a 4 = (a 0) ^ 2 := by simp
  have h5 : veroneseMap a 5 = (a 1) ^ 2 := by simp
  have h6 : veroneseMap a 6 = (a 2) ^ 2 := by simp
  rw [h00, h4, h5, h6]
  have ha0 := abs_mul_abs_le_sq_add_sq (a 0) 1
  have ha1 := abs_mul_abs_le_sq_add_sq (a 1) 1
  have ha2 := abs_mul_abs_le_sq_add_sq (a 2) 1
  have h01 := abs_mul_abs_le_sq_add_sq (a 0) (a 1)
  have h02 := abs_mul_abs_le_sq_add_sq (a 0) (a 2)
  have h12 := abs_mul_abs_le_sq_add_sq (a 1) (a 2)
  norm_num at ha0 ha1 ha2
  fin_cases k <;> simp <;>
    linarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]

private lemma interior_nonempty_of_basis_subset {m : ℕ} {C : PointedCone ℝ (Fin m → ℝ)}
    {b : Fin m → (Fin m → ℝ)} (hb_mem : ∀ i, b i ∈ C) (hb_li : LinearIndependent ℝ b) :
    (@interior (Fin m → ℝ) (TauCeti.finestLocallyConvexTopology _) (C : Set _)).Nonempty := by
  let B : Module.Basis (Fin m) ℝ (Fin m → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank' b hb_li (by simp)
  let e : Fin m → ℝ := ∑ i : Fin m, B i
  refine ⟨e, ?_⟩
  rw [mem_interior_finestLocallyConvexTopology_iff_algebraicCore C.convex]
  intro x
  let M : ℝ := 1 + ∑ i : Fin m, |B.repr x i|
  have hM : 0 < M := lt_of_lt_of_le one_pos
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  refine ⟨M⁻¹, inv_pos.mpr hM, ?_⟩
  have heq : e + M⁻¹ • x = ∑ i : Fin m, (1 + M⁻¹ * B.repr x i) • B i := by
    conv_lhs => rw [← B.sum_repr x]
    simp only [e, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, add_smul, one_smul]
  rw [heq]
  refine C.sum_mem fun i _ ↦ C.smul_mem ?_ ?_
  · have hle : |B.repr x i| ≤ M := by
      have := Finset.single_le_sum (f := fun j : Fin m ↦ |B.repr x j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      linarith
    have h2 : M⁻¹ * |B.repr x i| ≤ 1 := by rw [inv_mul_le_iff₀ hM, mul_one]; exact hle
    have := neg_abs_le (B.repr x i)
    nlinarith [inv_pos.mpr hM]
  · have hB_eq : B i = b i :=
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' b hb_li (by simp)) i
    rw [hB_eq]
    exact hb_mem i

/-- `veroneseCone` is a proper convex cone in `Fin 10 → ℝ`. -/
theorem isProperCone_veroneseCone : veroneseCone.IsProperCone := by
  have hflc := finestLocallyConvexTopology_eq_of_finiteDimensional (V := Fin 10 → ℝ)
  refine ⟨fun c hc hnc ↦ ?_, ?_, interior_nonempty_of_basis_subset
    (fun i ↦ subset_closure (PointedCone.subset_hull ⟨veroneseSimplexPts i, rfl⟩))
    linearIndependent_veroneseSimplexPts⟩
  · have hbound : ∀ x ∈ (veroneseCone : Set (Fin 10 → ℝ)), ∀ k : Fin 10,
        |x k| ≤ x 0 + x 4 + x 5 + x 6 := by
      let S : Set (Fin 10 → ℝ) := {x | ∀ k : Fin 10, |x k| ≤ x 0 + x 4 + x 5 + x 6}
      have hS_closed : IsClosed S := by
        rw [show S = ⋂ k : Fin 10, {x : Fin 10 → ℝ | |x k| ≤ x 0 + x 4 + x 5 + x 6} by
          ext x; simp [S]]
        exact isClosed_iInter fun k ↦ isClosed_le (continuous_apply k).abs
          (show Continuous fun x : Fin 10 → ℝ ↦ x 0 + x 4 + x 5 + x 6 by fun_prop)
      have hS_hull : (PointedCone.hull ℝ (Set.range veroneseMap) : Set (Fin 10 → ℝ)) ⊆ S := by
        intro x hx
        change x ∈ PointedCone.hull ℝ (Set.range veroneseMap) at hx
        rw [PointedCone.mem_hull_set] at hx
        obtain ⟨f, hf_supp, hf_nn, rfl⟩ := hx
        intro k
        simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hstep : ∀ v ∈ f.support,
            |f v * v k| ≤ f v * (v 0 + v 4 + v 5 + v 6) := fun v hv ↦ by
          obtain ⟨a, ha_eq⟩ := hf_supp hv
          rw [← ha_eq, abs_mul, abs_of_nonneg (ha_eq ▸ hf_nn v)]
          exact mul_le_mul_of_nonneg_left (veronese_coord_abs_le a k) (ha_eq ▸ hf_nn v)
        refine (Finset.sum_le_sum hstep).trans_eq ?_
        simp_rw [mul_add, Finset.sum_add_distrib]
      exact fun x hx k ↦ closure_minimal hS_hull hS_closed hx k
    have h1 := hbound c hc 0
    have h2 := hbound (-c) hnc 0
    have hsum0 : c 0 + c 4 + c 5 + c 6 = 0 := by
      simp only [Pi.neg_apply, abs_neg] at h2
      linarith [abs_nonneg (c 0)]
    ext k
    have hk := hbound c hc k
    rw [hsum0] at hk
    exact abs_nonpos_iff.mp hk
  · rw [hflc]
    exact (PointedCone.hull ℝ (Set.range veroneseMap)).isClosed_topologicalClosure

/-- **Non-lift of the Veronese minimal operator system (`lines 252–278`):**
`minimalOpSys veroneseCone isProperCone_veroneseCone` is not a free spectrahedrop of any size `d`,
by `\label{cor:obstruction}` applied to the Choi–Hillar–Nie matrix polynomial. -/
theorem not_isFreeSpectrahedrop_minimalOpSys_veroneseCone (d : ℕ) :
    ¬ IsFreeSpectrahedrop (minimalOpSys veroneseCone isProperCone_veroneseCone) d :=
  not_isFreeSpectrahedrop_minimalOpSys_of_homog_nonSohs veroneseDegTwoBasis
    isProperCone_veroneseCone choiMatrixPolyComplex isHomogeneous_choiMatrixPolyComplex
    (fun a ↦ by simpa [choiMatrixEval_def] using posSemidef_choiMatrixEval a)
    not_isSumOfHermitianSquares_choiMatrixPoly
    (fun u ↦ by
      obtain ⟨A, hAherm, hAeq⟩ := choiMatrixEval_sub_in_veroneseSpan u
      refine ⟨fun k ↦ ⟨A k, selfAdjoint.mem_iff.mpr
        (Matrix.isHermitian_iff_isSelfAdjoint.mp (hAherm k))⟩, fun a ↦ ?_⟩
      simpa [choiMatrixEval_def, sub_eq_add_neg] using hAeq a) d

end VeroneseApplication

/-! ### Section 3: Domain and Properness Witnesses for `\label{cor:obstruction}` -/

section ObstructionErrataWitnesses

/-- Simplex cone spanned by the 10 Veronese points `veroneseSimplexPts`. -/
def veroneseSimplexCone : PointedCone ℝ (Fin 10 → ℝ) :=
  (PointedCone.hull ℝ
    (Set.range (fun i : Fin 10 ↦ veroneseMap (veroneseSimplexPts i)))).topologicalClosure

lemma veroneseSimplexCone_def :
    veroneseSimplexCone = (PointedCone.hull ℝ
      (Set.range (fun i : Fin 10 ↦ veroneseMap (veroneseSimplexPts i)))).topologicalClosure := rfl

private lemma veroneseSimplexEquiv_cone :
    ∃ e : (Fin 10 → ℝ) ≃ₗ[ℝ] (Fin 10 → ℝ),
      veroneseSimplexCone = (nonnegOrthantCone 10).map e.toLinearMap := by
  let B : Module.Basis (Fin 10) ℝ (Fin 10 → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank'
      (fun i : Fin 10 ↦ veroneseMap (veroneseSimplexPts i))
      linearIndependent_veroneseSimplexPts (by simp)
  let e : (Fin 10 → ℝ) ≃ₗ[ℝ] (Fin 10 → ℝ) := B.equivFun.symm
  have he_single : ∀ i : Fin 10, e (Pi.single i (1 : ℝ)) = veroneseMap (veroneseSimplexPts i) :=
    fun i ↦ by
      have h1 : e (Pi.single i (1 : ℝ)) = B i := by
        rw [show e (Pi.single i (1 : ℝ)) = B.equivFun.symm (Pi.single i (1 : ℝ)) from rfl,
          B.equivFun_symm_apply]
        simp
      rw [h1]
      exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _
        linearIndependent_veroneseSimplexPts _) i
  have hmap_hull : (nonnegOrthantCone 10).map e.toLinearMap =
      PointedCone.hull ℝ (Set.range fun i ↦ veroneseMap (veroneseSimplexPts i)) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x, hx, rfl⟩
      change e x ∈ _
      rw [show x = ∑ i : Fin 10, x i • Pi.single i (1 : ℝ) by
        ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
      refine (PointedCone.hull ℝ _).sum_mem fun i _ ↦ ?_
      rw [e.map_smul, he_single i]
      exact (PointedCone.hull ℝ _).smul_mem (hx i) (PointedCone.subset_hull ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, fun j ↦ by by_cases hj : j = i <;> simp [hj], he_single i⟩
  have hclosed : IsClosed ((nonnegOrthantCone 10).map e.toLinearMap : Set (Fin 10 → ℝ)) := by
    have hflc := finestLocallyConvexTopology_eq_of_finiteDimensional (V := Fin 10 → ℝ)
    have hp := ((isProperCone_nonnegOrthant 10).map_linearEquiv e).2.1
    rw [hflc] at hp
    exact hp
  refine ⟨e, ?_⟩
  rw [veroneseSimplexCone_def, ← hmap_hull]
  ext x
  change x ∈ closure ((nonnegOrthantCone 10).map e.toLinearMap : Set (Fin 10 → ℝ)) ↔ _
  rw [hclosed.closure_eq]
  rfl

/-- `veroneseSimplexCone` is a proper cone in `Fin 10 → ℝ`. -/
theorem isProperCone_veroneseSimplexCone : veroneseSimplexCone.IsProperCone := by
  obtain ⟨e, he⟩ := veroneseSimplexEquiv_cone
  rw [he]
  exact (isProperCone_nonnegOrthant 10).map_linearEquiv e

/-- **Domain witness for `\label{cor:obstruction}`**: when `S = Set.range veroneseSimplexPts` is a
10-point subset instead of `ℝ^3`, `C = \overline{\mathrm{cc}}(q(S))` is a proper simplex cone and
all polynomial and translation-closure hypotheses of `\label{cor:obstruction}` still hold for
`choiMatrixPolyComplex`, yet `C^min` is a free spectrahedron of size `10`. -/
theorem isFreeSpectrahedron_minimalOpSys_veroneseSimplexCone :
    IsFreeSpectrahedron
      (minimalOpSys veroneseSimplexCone isProperCone_veroneseSimplexCone) 10 := by
  obtain ⟨e, he⟩ := veroneseSimplexEquiv_cone
  have hprop := isProperCone_nonnegOrthant 10
  obtain ⟨ψ, hψ⟩ := isFreeSpectrahedron_minimalOpSys_nonnegOrthant 10
  refine ⟨ψ.comp e.symm.toLinearMap, fun s ↦ ?_⟩
  have hcomm1 : ∀ (φ : (Fin 10 → ℝ) →ₗ[ℝ] HermitianMat s)
      (b : (Fin 10 → ℝ) ⊗[ℝ] HermitianMat s),
      (dualTensorEquiv (Fin 10 → ℝ) s).symm (φ.comp e.symm.toLinearMap) b =
        (dualTensorEquiv (Fin 10 → ℝ) s).symm φ (matrixAmplify e.symm.toLinearMap s b) := by
    intro φ b
    induction b using TensorProduct.inductionOn with
    | tmul x M => simp
    | add u v hu hv => simp [map_add, hu, hv]
  have hcomm2 : ∀ (φ : (Fin 10 → ℝ) →ₗ[ℝ] HermitianMat s)
      (b : (Fin 10 → ℝ) ⊗[ℝ] HermitianMat s),
      (dualTensorEquiv (Fin 10 → ℝ) s).symm (φ.comp e.toLinearMap)
          (matrixAmplify e.symm.toLinearMap s b) =
        (dualTensorEquiv (Fin 10 → ℝ) s).symm φ b := by
    intro φ b
    induction b using TensorProduct.inductionOn with
    | tmul x M => simp
    | add u v hu hv => simp [map_add, hu, hv]
  have hcomap_simp : (minimalOpSys veroneseSimplexCone isProperCone_veroneseSimplexCone).cone s =
      ((minimalOpSys (nonnegOrthantCone 10) hprop).cone s).comap
        (matrixAmplify e.symm.toLinearMap s) := by
    ext a
    simp only [mem_minimalOpSys_cone, PointedCone.mem_comap, he]
    constructor
    · intro ha φ hφ
      have h1 := ha (φ.comp e.symm.toLinearMap) fun c hc ↦ by
        rcases hc with ⟨x, hx, rfl⟩
        simpa using hφ x hx
      rwa [← hcomm1 φ a]
    · intro ha φ hφ
      have h1 := ha (φ.comp e.toLinearMap) fun x hx ↦ hφ _ ⟨x, hx, rfl⟩
      rwa [← hcomm2 φ a]
  rw [hcomap_simp, hψ s, matrixAmplify_comp, PointedCone.comap_comap]

/-- Veronese degree-$\le 2$ basis augmented with `x_0^3`. -/
def veroneseWithCubeBasis : Fin 11 → MvPolynomial (Fin 3) ℝ := fun k ↦
  if hk : k.1 < 10 then veroneseDegTwoBasis ⟨k.1, hk⟩ else MvPolynomial.X 0 ^ 3

lemma veroneseWithCubeBasis_def (k : Fin 11) :
    veroneseWithCubeBasis k =
      if hk : k.1 < 10 then veroneseDegTwoBasis ⟨k.1, hk⟩ else MvPolynomial.X 0 ^ 3 := rfl

/-- Evaluation map for `veroneseWithCubeBasis`. -/
def veroneseWithCubeMap (a : Fin 3 → ℝ) (k : Fin 11) : ℝ :=
  MvPolynomial.eval a (veroneseWithCubeBasis k)

lemma veroneseWithCubeMap_def (a : Fin 3 → ℝ) (k : Fin 11) :
    veroneseWithCubeMap a k = MvPolynomial.eval a (veroneseWithCubeBasis k) := rfl

@[simp, grind =] lemma veroneseWithCubeMap_apply (a : Fin 3 → ℝ) (k : Fin 11) :
    veroneseWithCubeMap a k = MvPolynomial.eval a (veroneseWithCubeBasis k) := rfl

/-- The Choi–Hillar–Nie matrix polynomial also satisfies translation closure inside
`\mathrm{span}_{\mathrm{Her}_3(\mathbb{C})}(veroneseWithCubeBasis)`. -/
theorem choiMatrixEval_sub_in_veroneseWithCubeSpan (u : Fin 3 → ℝ) :
    ∃ A : Fin 11 → HermitianMat 3, ∀ a : Fin 3 → ℝ,
      choiMatrixEval (a - u) =
        ∑ k : Fin 11, ((MvPolynomial.eval a (veroneseWithCubeBasis k) : ℝ) : ℂ) • (A k).val := by
  obtain ⟨A₀, hAherm, hAeq⟩ := choiMatrixEval_sub_in_veroneseSpan u
  let A : Fin 11 → HermitianMat 3 := fun k ↦
    if hk : k.1 < 10 then
      ⟨A₀ ⟨k.1, hk⟩, selfAdjoint.mem_iff.mpr
        (Matrix.isHermitian_iff_isSelfAdjoint.mp (hAherm ⟨k.1, hk⟩))⟩
    else 0
  refine ⟨A, fun a ↦ ?_⟩
  rw [hAeq a, ← Fin.sum_congr' (f := fun k : Fin 11 ↦
      ((MvPolynomial.eval a (veroneseWithCubeBasis k) : ℝ) : ℂ) • (A k).val)
    (show 10 + 1 = 11 by rfl), Fin.sum_univ_add]
  have h10 : ∑ k : Fin 1,
      ((MvPolynomial.eval a (veroneseWithCubeBasis
        ((Fin.natAdd 10 k).cast (show 10 + 1 = 11 by rfl))) : ℝ) : ℂ) •
        (A ((Fin.natAdd 10 k).cast (show 10 + 1 = 11 by rfl))).val = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      simp [A]
  rw [h10, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [A, veroneseWithCubeBasis]

/-- **Properness witness for `\label{cor:obstruction}`**: augmenting `veroneseDegTwoBasis` with
`x_0^3` preserves all polynomial and translation-closure hypotheses for `choiMatrixPolyComplex`,
yet `C = \overline{\mathrm{cc}}(q(\mathbb{R}^3))` contains `± e_{10}` and fails to be proper. -/
theorem not_isProperCone_veroneseWithCubeCone :
    ¬ PointedCone.IsProperCone
        ((PointedCone.hull ℝ (Set.range veroneseWithCubeMap)).topologicalClosure) := by
  intro hproper
  let C : PointedCone ℝ (Fin 11 → ℝ) :=
    (PointedCone.hull ℝ (Set.range veroneseWithCubeMap)).topologicalClosure
  let e10 : Fin 11 → ℝ := Pi.single 10 1
  have hray : ∀ sign : ℝ, sign = 1 ∨ sign = -1 →
      (sign • e10) ∈ (C : Set (Fin 11 → ℝ)) := fun sign hsign ↦ by
    let seq : ℕ → Fin 11 → ℝ := fun n ↦
      ((1 / ((n : ℝ) + 1)) ^ 3) • veroneseWithCubeMap ![sign * ((n : ℝ) + 1), 0, 0]
    have hseq_mem : ∀ n : ℕ, seq n ∈ (PointedCone.hull ℝ (Set.range veroneseWithCubeMap) :
        Set (Fin 11 → ℝ)) := fun n ↦
      (PointedCone.hull ℝ _).smul_mem (pow_nonneg (by positivity) 3)
        (PointedCone.subset_hull ⟨![sign * ((n : ℝ) + 1), 0, 0], rfl⟩)
    have htend : Tendsto seq atTop (𝓝 (sign • e10)) := by
      rw [tendsto_pi_nhds]
      intro k
      have hdiv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
      have hcoord : ∀ n : ℕ, seq n k =
          if k = 0 then ((n : ℝ) + 1)⁻¹ ^ 3
          else if k = 1 then sign * ((n : ℝ) + 1)⁻¹ ^ 2
          else if k = 4 then ((n : ℝ) + 1)⁻¹
          else if k = 10 then sign
          else 0 := fun n ↦ by
        have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
        have hsign_sq : sign ^ 2 = 1 := by rcases hsign with rfl | rfl <;> norm_num
        have hsign_cube : sign ^ 3 = sign := by rcases hsign with rfl | rfl <;> norm_num
        fin_cases k <;>
          simp [seq, veroneseWithCubeMap, veroneseWithCubeBasis, mul_pow, hsign_sq, hsign_cube] <;>
          field_simp [hpos]
      simp_rw [hcoord]
      fin_cases k
      · simpa [e10] using hdiv.pow 3
      · simpa [e10] using (tendsto_const_nhds.mul (hdiv.pow 2))
      · simp [e10]
      · simp [e10]
      · simpa [e10] using hdiv
      · simp [e10]
      · simp [e10]
      · simp [e10]
      · simp [e10]
      · simp [e10]
      · simp [e10]
    exact mem_closure_of_tendsto htend (Eventually.of_forall hseq_mem)
  have he_pos : e10 ∈ C := by simpa using hray 1 (Or.inl rfl)
  have he_neg : -e10 ∈ C := by simpa using hray (-1) (Or.inr rfl)
  have he0 : e10 = 0 := hproper.1 e10 he_pos he_neg
  have h10 : (1 : ℝ) = 0 := by simpa [e10] using congrFun he0 10
  norm_num at h10

end ObstructionErrataWitnesses

end Papers.arxiv_2508_15348.OperatorSystem
