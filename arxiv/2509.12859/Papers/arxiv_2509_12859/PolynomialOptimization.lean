module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Buehrle, Christoph Stiller,
   "Polynomial Optimization via Random Projection and Consensus", arXiv:2509.12859,
   https://arxiv.org/abs/2509.12859v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.SOSConvex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Sum-of-Squares Polynomial Optimization, Measure Duality, and Four-Double-Zero Benchmark

This module formalizes under standard Lean axioms the polynomial optimization problem, its
Gram-matrix semidefinite programming representation, its dual Borel measure program, weak and
box-constrained strong duality, minimizer support concentration, and the bivariate degree-8
four-double-zero benchmark problem from Buehrle and Stiller (`arXiv:2509.12859`):

1. **Multivariate and univariate sum-of-squares polynomial optimization**:
   bounded-degree, global degree-free, and semialgebraic quadratic-module feasible lower-bound sets
   `popBoundedSOSFeasible`, `popSOSFeasible`, `popQuadModFeasible` and their `EReal` optimal values
   `popBoundedSOSOptVal`, `popSOSOptVal`, `popQuadModOptVal`; pointwise lower-bound soundness;
   degree monotonicity and degree-exactness; equivalence with positive semidefinite Gram matrices
   in `ProperCone.psdCone`; and the univariate canonical monomial basis `[1, x, ..., x^d]` Gram
   representation `uniMonomialVec` and `uniGramPoly`.
2. **Dual measure program and probability-density concentration**:
   the integral pairing `measurePairing`, the dual measure feasible set `popMeasureFeasible` and
   optimal value `popMeasureOptVal`, equivalence with probability measures supported on `X`, weak
   POP–measure duality (unconstrained and semialgebraic), exact equality between `popMeasureOptVal`
   and the pointwise infimum of `p` on `X`, almost-everywhere support concentration of optimal dual
   measures on global minimizers, and Putinar-based strong POP–measure duality on compact
   coordinate boxes (`boxGeneratorSet`).
3. **Bivariate degree-8 benchmark with four double zeros**:
   the polynomial `fourDoubleZerosPoly` in `MvPolynomial (Fin 2) ℝ`, exact total degree `8`,
   explicit half-degree-`4` sum-of-squares decomposition, exact four-point zero locus `(±1, ±1)`,
   double-zero multiplicity (vanishing gradient and positive-definite Hessian `256 • 1` at each
   zero), exact primal and dual optimal value `0`, and dual attainment by convex combinations
   `fourDoubleZeroMixture` of the four Dirac measures at `(±1, ±1)`.

## Main declarations

- `Papers.arxiv_2509_12859.popBoundedSOSFeasible`,
  `Papers.arxiv_2509_12859.popBoundedSOSOptVal`,
  `Papers.arxiv_2509_12859.popSOSFeasible`,
  `Papers.arxiv_2509_12859.popSOSOptVal`,
  `Papers.arxiv_2509_12859.popQuadModFeasible`,
  `Papers.arxiv_2509_12859.popQuadModOptVal`,
  `Papers.arxiv_2509_12859.mem_popBoundedSOSFeasible_iff_exists_gramPoly`.
- `Papers.arxiv_2509_12859.uniMonomialVec`,
  `Papers.arxiv_2509_12859.uniGramPoly`,
  `Papers.arxiv_2509_12859.exists_mem_psdCone_uniGramPoly_iff`.
- `Papers.arxiv_2509_12859.measurePairing`,
  `Papers.arxiv_2509_12859.popMeasureFeasible`,
  `Papers.arxiv_2509_12859.popMeasureOptVal`,
  `Papers.arxiv_2509_12859.mem_popMeasureFeasible_iff_isProbabilityMeasure`,
  `Papers.arxiv_2509_12859.popSOSOptVal_le_popMeasureOptVal`,
  `Papers.arxiv_2509_12859.popQuadModOptVal_le_popMeasureOptVal`,
  `Papers.arxiv_2509_12859.popMeasureOptVal_eq_sInf_eval`,
  `Papers.arxiv_2509_12859.measurePairing_eq_min_iff_ae_eq`,
  `Papers.arxiv_2509_12859.popQuadModOptVal_eq_popMeasureOptVal_of_box_bounds`,
  `Papers.arxiv_2509_12859.boxGeneratorSet`,
  `Papers.arxiv_2509_12859.popQuadModOptVal_boxGeneratorSet`.
- `Papers.arxiv_2509_12859.fourDoubleZerosPoly`,
  `Papers.arxiv_2509_12859.totalDegree_fourDoubleZerosPoly`,
  `Papers.arxiv_2509_12859.isBoundedDegreeSOS_fourDoubleZerosPoly`,
  `Papers.arxiv_2509_12859.eval_fourDoubleZerosPoly_eq_zero_iff`,
  `Papers.arxiv_2509_12859.eval_pderiv_fourDoubleZerosPoly_eq_zero`,
  `Papers.arxiv_2509_12859.posDef_hessian_fourDoubleZerosPoly`,
  `Papers.arxiv_2509_12859.popBoundedSOSOptVal_fourDoubleZerosPoly`,
  `Papers.arxiv_2509_12859.popSOSOptVal_fourDoubleZerosPoly`,
  `Papers.arxiv_2509_12859.popMeasureOptVal_fourDoubleZerosPoly`,
  `Papers.arxiv_2509_12859.fourDoubleZeroPoint`,
  `Papers.arxiv_2509_12859.fourDoubleZeroMixture`,
  `Papers.arxiv_2509_12859.measurePairing_fourDoubleZeroMixture`.

## Source correspondence

Corresponds to `arXiv:2509.12859` (`main.tex`):
- Section 1.1, `\label{eq:pop}` and Footnote 1:
  `popBoundedSOSFeasible`, `popBoundedSOSOptVal`, `popSOSFeasible`, `popSOSOptVal`,
  `popQuadModFeasible`, `popQuadModOptVal`, `le_eval_of_mem_popBoundedSOSFeasible`,
  `le_eval_of_mem_popSOSFeasible`, `le_eval_of_mem_popQuadModFeasible`,
  `popBoundedSOSOptVal_mono`, `popBoundedSOSOptVal_le_popSOSOptVal`,
  `mem_popBoundedSOSFeasible_iff_exists_gramPoly`, `eval_sub_eq_monomialVec_quadForm`,
  `monomialVec_quadForm_nonneg`, `uniMonomialVec`, `uniGramPoly`, `eval_uniGramPoly`,
  `degree_uniGramPoly_le`, `exists_mem_psdCone_uniGramPoly_iff`,
  `eval_nonneg_of_exists_mem_psdCone_uniGramPoly`.
- Appendix A and Section 4.1 (line 126):
  `measurePairing`, `popMeasureFeasible`, `popMeasureOptVal`,
  `mem_popMeasureFeasible_iff_isProbabilityMeasure`, `popBoundedSOSOptVal_le_popMeasureOptVal`,
  `popSOSOptVal_le_popMeasureOptVal`, `popQuadModOptVal_le_popMeasureOptVal`,
  `dirac_mem_popMeasureFeasible`, `popMeasureOptVal_eq_sInf_eval`,
  `measurePairing_eq_min_iff_ae_eq`, `coe_measurePairing_eq_popMeasureOptVal_iff_ae_eq`,
  `popQuadModOptVal_eq_popMeasureOptVal_of_box_bounds`, `boxGeneratorSet`,
  `popQuadModOptVal_boxGeneratorSet`.
- Section 4.1 (line 87 and Table 1):
  `fourDoubleZerosPoly`, `totalDegree_fourDoubleZerosPoly`,
  `isBoundedDegreeSOS_fourDoubleZerosPoly`, `eval_fourDoubleZerosPoly_eq_zero_iff`,
  `eval_pderiv_fourDoubleZerosPoly_eq_zero`, `hessian_eval_fourDoubleZerosPoly`,
  `posDef_hessian_fourDoubleZerosPoly`, `popBoundedSOSOptVal_fourDoubleZerosPoly`,
  `popSOSOptVal_fourDoubleZerosPoly`, `popMeasureOptVal_fourDoubleZerosPoly`,
  `fourDoubleZeroPoint`, `fourDoubleZeroMixture`, `fourDoubleZeroMixture_mem_popMeasureFeasible`,
  `measurePairing_fourDoubleZeroMixture`,
  `measurePairing_fourDoubleZerosPoly_eq_zero_iff_ae_mem_range`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix ENNReal

namespace Papers.arxiv_2509_12859

/-! ### Sum-of-squares polynomial optimization and Gram-matrix representation -/

section MultivariateSOSPOP

variable {σ : Type*}

/-- Feasible set of real lower bounds `lam : ℝ` for the bounded-degree sum-of-squares polynomial
optimization problem of half-degree `d` on `p : MvPolynomial σ ℝ`, consisting of all `lam` such
that `p - C lam` is a bounded-degree sum of squares of half-degree at most `d`. -/
def popBoundedSOSFeasible (d : ℕ) (p : MvPolynomial σ ℝ) : Set ℝ :=
  {lam : ℝ | Optimization.SumOfSquares.IsBoundedDegreeSOS d (p - MvPolynomial.C lam)}

/-- Definitional formula for `popBoundedSOSFeasible`. -/
theorem popBoundedSOSFeasible_def (d : ℕ) (p : MvPolynomial σ ℝ) :
    popBoundedSOSFeasible d p =
      {lam : ℝ | Optimization.SumOfSquares.IsBoundedDegreeSOS d (p - MvPolynomial.C lam)} := rfl

/-- Membership characterization for `popBoundedSOSFeasible`. -/
@[simp, grind =] theorem mem_popBoundedSOSFeasible_iff {d : ℕ} {p : MvPolynomial σ ℝ} {lam : ℝ} :
    lam ∈ popBoundedSOSFeasible d p ↔
      Optimization.SumOfSquares.IsBoundedDegreeSOS d (p - MvPolynomial.C lam) := Iff.rfl

/-- Optimal value in `EReal` of the bounded-degree sum-of-squares polynomial optimization problem
of half-degree `d` on `p : MvPolynomial σ ℝ`. -/
noncomputable def popBoundedSOSOptVal (d : ℕ) (p : MvPolynomial σ ℝ) : EReal :=
  sSup ((fun lam : ℝ ↦ (lam : EReal)) '' popBoundedSOSFeasible d p)

/-- Definitional formula for `popBoundedSOSOptVal`. -/
theorem popBoundedSOSOptVal_def (d : ℕ) (p : MvPolynomial σ ℝ) :
    popBoundedSOSOptVal d p =
      sSup ((fun lam : ℝ ↦ (lam : EReal)) '' popBoundedSOSFeasible d p) := rfl

/-- Feasible set of real lower bounds `lam : ℝ` for the global degree-free sum-of-squares
polynomial optimization problem on `p : MvPolynomial σ ℝ`, consisting of all `lam` such that
`p - C lam` is a sum of squares. -/
def popSOSFeasible (p : MvPolynomial σ ℝ) : Set ℝ :=
  {lam : ℝ | IsSumSq (p - MvPolynomial.C lam)}

/-- Definitional formula for `popSOSFeasible`. -/
theorem popSOSFeasible_def (p : MvPolynomial σ ℝ) :
    popSOSFeasible p = {lam : ℝ | IsSumSq (p - MvPolynomial.C lam)} := rfl

/-- Membership characterization for `popSOSFeasible`. -/
@[simp, grind =] theorem mem_popSOSFeasible_iff {p : MvPolynomial σ ℝ} {lam : ℝ} :
    lam ∈ popSOSFeasible p ↔ IsSumSq (p - MvPolynomial.C lam) := Iff.rfl

/-- Optimal value in `EReal` of the global degree-free sum-of-squares polynomial optimization
problem on `p : MvPolynomial σ ℝ`. -/
noncomputable def popSOSOptVal (p : MvPolynomial σ ℝ) : EReal :=
  sSup ((fun lam : ℝ ↦ (lam : EReal)) '' popSOSFeasible p)

/-- Definitional formula for `popSOSOptVal`. -/
theorem popSOSOptVal_def (p : MvPolynomial σ ℝ) :
    popSOSOptVal p = sSup ((fun lam : ℝ ↦ (lam : EReal)) '' popSOSFeasible p) := rfl

/-- Feasible set of real lower bounds `lam : ℝ` for the semialgebraic quadratic-module polynomial
optimization problem on `MvPolynomial.basicClosedSet G`, consisting of all `lam` such that
`p - C lam` belongs to `AddSubmonoid.quadraticModuleClosure G`. -/
def popQuadModFeasible (G : Set (MvPolynomial σ ℝ)) (p : MvPolynomial σ ℝ) : Set ℝ :=
  {lam : ℝ | p - MvPolynomial.C lam ∈ AddSubmonoid.quadraticModuleClosure G}

/-- Definitional formula for `popQuadModFeasible`. -/
theorem popQuadModFeasible_def (G : Set (MvPolynomial σ ℝ)) (p : MvPolynomial σ ℝ) :
    popQuadModFeasible G p =
      {lam : ℝ | p - MvPolynomial.C lam ∈ AddSubmonoid.quadraticModuleClosure G} := rfl

/-- Membership characterization for `popQuadModFeasible`. -/
@[simp, grind =] theorem mem_popQuadModFeasible_iff {G : Set (MvPolynomial σ ℝ)}
    {p : MvPolynomial σ ℝ} {lam : ℝ} :
    lam ∈ popQuadModFeasible G p ↔
      p - MvPolynomial.C lam ∈ AddSubmonoid.quadraticModuleClosure G := Iff.rfl

/-- Optimal value in `EReal` of the semialgebraic quadratic-module polynomial optimization problem
on `MvPolynomial.basicClosedSet G`. -/
noncomputable def popQuadModOptVal (G : Set (MvPolynomial σ ℝ)) (p : MvPolynomial σ ℝ) : EReal :=
  sSup ((fun lam : ℝ ↦ (lam : EReal)) '' popQuadModFeasible G p)

/-- Definitional formula for `popQuadModOptVal`. -/
theorem popQuadModOptVal_def (G : Set (MvPolynomial σ ℝ)) (p : MvPolynomial σ ℝ) :
    popQuadModOptVal G p = sSup ((fun lam : ℝ ↦ (lam : EReal)) '' popQuadModFeasible G p) := rfl

/-- Every bounded-degree sum-of-squares feasible lower bound `lam ∈ popBoundedSOSFeasible d p` is
a global pointwise lower bound for `p` on `σ → ℝ`. -/
theorem le_eval_of_mem_popBoundedSOSFeasible {d : ℕ} {p : MvPolynomial σ ℝ} {lam : ℝ}
    (hlam : lam ∈ popBoundedSOSFeasible d p) (x : σ → ℝ) :
    lam ≤ MvPolynomial.eval x p := by
  have h := (mem_popBoundedSOSFeasible_iff.mp hlam).eval_nonneg x
  simp only [map_sub, MvPolynomial.eval_C] at h
  linarith

/-- Every sum-of-squares feasible lower bound `lam ∈ popSOSFeasible p` is a global pointwise lower
bound for `p` on `σ → ℝ`. -/
theorem le_eval_of_mem_popSOSFeasible {p : MvPolynomial σ ℝ} {lam : ℝ}
    (hlam : lam ∈ popSOSFeasible p) (x : σ → ℝ) :
    lam ≤ MvPolynomial.eval x p := by
  have h := MvPolynomial.isSumSq_eval_nonneg (mem_popSOSFeasible_iff.mp hlam) x
  simp only [map_sub, MvPolynomial.eval_C] at h
  linarith

/-- Every quadratic-module feasible lower bound `lam ∈ popQuadModFeasible G p` is a pointwise lower
bound for `p` on the semialgebraic set `MvPolynomial.basicClosedSet G`. -/
theorem le_eval_of_mem_popQuadModFeasible {G : Set (MvPolynomial σ ℝ)} {p : MvPolynomial σ ℝ}
    {lam : ℝ} (hlam : lam ∈ popQuadModFeasible G p) {x : σ → ℝ}
    (hx : x ∈ MvPolynomial.basicClosedSet G) :
    lam ≤ MvPolynomial.eval x p := by
  rw [← MvPolynomial.basicClosedSet_quadraticModuleClosure] at hx
  have h := MvPolynomial.mem_basicClosedSet_iff.mp hx _ (mem_popQuadModFeasible_iff.mp hlam)
  simp only [map_sub, MvPolynomial.eval_C] at h
  linarith

/-- Monotonicity of `popBoundedSOSFeasible` in the half-degree bound `d`. -/
theorem popBoundedSOSFeasible_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (p : MvPolynomial σ ℝ) :
    popBoundedSOSFeasible d₁ p ⊆ popBoundedSOSFeasible d₂ p :=
  fun _ hlam ↦ (mem_popBoundedSOSFeasible_iff.mp hlam).mono hd

/-- Every bounded-degree SOS feasible lower bound belongs to `popSOSFeasible p`. -/
theorem popBoundedSOSFeasible_subset_popSOSFeasible (d : ℕ) (p : MvPolynomial σ ℝ) :
    popBoundedSOSFeasible d p ⊆ popSOSFeasible p :=
  fun _ hlam ↦ (mem_popBoundedSOSFeasible_iff.mp hlam).isSumSq

/-- Every global SOS feasible lower bound belongs to `popQuadModFeasible G p` for any generator set
`G`. -/
theorem popSOSFeasible_subset_popQuadModFeasible (G : Set (MvPolynomial σ ℝ))
    (p : MvPolynomial σ ℝ) :
    popSOSFeasible p ⊆ popQuadModFeasible G p :=
  fun _ hlam ↦ (AddSubmonoid.isQuadraticModule_quadraticModuleClosure G).mem_of_isSumSq
    (mem_popSOSFeasible_iff.mp hlam)

/-- Monotonicity of `popBoundedSOSOptVal` in the half-degree bound `d`. -/
theorem popBoundedSOSOptVal_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (p : MvPolynomial σ ℝ) :
    popBoundedSOSOptVal d₁ p ≤ popBoundedSOSOptVal d₂ p :=
  sSup_le_sSup (Set.image_mono (popBoundedSOSFeasible_mono hd p))

/-- The bounded-degree SOS optimal value of any half-degree `d` is bounded above by the global
degree-free SOS optimal value `popSOSOptVal p`. -/
theorem popBoundedSOSOptVal_le_popSOSOptVal (d : ℕ) (p : MvPolynomial σ ℝ) :
    popBoundedSOSOptVal d p ≤ popSOSOptVal p :=
  sSup_le_sSup (Set.image_mono (popBoundedSOSFeasible_subset_popSOSFeasible d p))

/-- The global SOS optimal value is bounded above by the quadratic-module SOS optimal value on any
semialgebraic locus `MvPolynomial.basicClosedSet G`. -/
theorem popSOSOptVal_le_popQuadModOptVal (G : Set (MvPolynomial σ ℝ)) (p : MvPolynomial σ ℝ) :
    popSOSOptVal p ≤ popQuadModOptVal G p :=
  sSup_le_sSup (Set.image_mono (popSOSFeasible_subset_popQuadModFeasible G p))

private lemma totalDegree_sub_C_le (p : MvPolynomial σ ℝ) (c : ℝ) :
    (p - MvPolynomial.C c).totalDegree ≤ p.totalDegree := by
  rw [sub_eq_add_neg, ← map_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le le_rfl (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _))

/-- When `p.totalDegree ≤ 2 * d`, the bounded-degree SOS feasible set of half-degree `d` coincides
with the global degree-free SOS feasible set `popSOSFeasible p`. -/
theorem popBoundedSOSFeasible_eq_popSOSFeasible_of_totalDegree_le {d : ℕ} {p : MvPolynomial σ ℝ}
    (hdeg : p.totalDegree ≤ 2 * d) :
    popBoundedSOSFeasible d p = popSOSFeasible p := by
  refine Set.Subset.antisymm (popBoundedSOSFeasible_subset_popSOSFeasible d p) fun lam hlam ↦ ?_
  exact mem_popBoundedSOSFeasible_iff.mpr <|
    Optimization.SumOfSquares.isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le
      (mem_popSOSFeasible_iff.mp hlam) ((totalDegree_sub_C_le p lam).trans hdeg)

/-- When `p.totalDegree ≤ 2 * d`, `popBoundedSOSOptVal d p` equals `popSOSOptVal p`. -/
theorem popBoundedSOSOptVal_eq_popSOSOptVal_of_totalDegree_le {d : ℕ} {p : MvPolynomial σ ℝ}
    (hdeg : p.totalDegree ≤ 2 * d) :
    popBoundedSOSOptVal d p = popSOSOptVal p := by
  rw [popBoundedSOSOptVal_def, popSOSOptVal_def,
    popBoundedSOSFeasible_eq_popSOSFeasible_of_totalDegree_le hdeg]

end MultivariateSOSPOP

section MultivariateGramSDP

variable {σ : Type*} [Fintype σ]

/-- **Multivariate Gram-Matrix Semidefinite Characterization of Bounded-Degree SOS POP**:
`lam` belongs to `popBoundedSOSFeasible d p` if and only if there exists a positive semidefinite
Gram matrix `Q ∈ ProperCone.psdCone (BoundedDegreeIndex σ d)` such that
`gramPoly Q.toMatrix + C lam = p`. -/
theorem mem_popBoundedSOSFeasible_iff_exists_gramPoly {d : ℕ} {p : MvPolynomial σ ℝ} {lam : ℝ} :
    lam ∈ popBoundedSOSFeasible d p ↔
      ∃ Q ∈ ProperCone.psdCone (Optimization.SumOfSquares.BoundedDegreeIndex σ d),
        Optimization.SumOfSquares.gramPoly Q.toMatrix + MvPolynomial.C lam = p := by
  rw [mem_popBoundedSOSFeasible_iff,
    Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_mem_psdCone]
  refine exists_congr fun Q ↦ and_congr_right fun _ ↦ ?_
  rw [eq_sub_iff_add_eq]

/-- Pointwise quadratic-form representation of `eval x p - lam` associated to a Gram matrix `Q`
satisfying `gramPoly Q + C lam = p`. -/
theorem eval_sub_eq_monomialVec_quadForm {d : ℕ} {p : MvPolynomial σ ℝ} {lam : ℝ}
    {Q : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d)
      (Optimization.SumOfSquares.BoundedDegreeIndex σ d) ℝ}
    (hQ : Optimization.SumOfSquares.gramPoly Q + MvPolynomial.C lam = p) (x : σ → ℝ) :
    MvPolynomial.eval x p - lam =
      dotProduct (Optimization.SumOfSquares.monomialVec d x)
        (Q *ᵥ Optimization.SumOfSquares.monomialVec d x) := by
  rw [← hQ, map_add, MvPolynomial.eval_C, add_sub_cancel_right,
    Optimization.SumOfSquares.eval_gramPoly]

/-- Nonnegativity of the monomial-vector quadratic form `v_d(x)ᵀ Q v_d(x)` for every
`Q ∈ ProperCone.psdCone (BoundedDegreeIndex σ d)` and `x : σ → ℝ`. -/
theorem monomialVec_quadForm_nonneg {d : ℕ}
    {Q : Matrix.SymmFrobenius (Optimization.SumOfSquares.BoundedDegreeIndex σ d)}
    (hQ : Q ∈ ProperCone.psdCone (Optimization.SumOfSquares.BoundedDegreeIndex σ d))
    (x : σ → ℝ) :
    0 ≤ dotProduct (Optimization.SumOfSquares.monomialVec d x)
      (Q.toMatrix *ᵥ Optimization.SumOfSquares.monomialVec d x) := by
  simpa only [star_trivial] using
    (ProperCone.mem_psdCone_iff.mp hQ).dotProduct_mulVec_nonneg
      (Optimization.SumOfSquares.monomialVec d x)

end MultivariateGramSDP

/-! ### Univariate canonical monomial basis Gram representation -/

section UnivariateGramSDP

/-- Univariate canonical monomial basis vector `[1, x, ..., x^d]` indexed by `Fin (d + 1)`. -/
def uniMonomialVec (d : ℕ) (x : ℝ) : Fin (d + 1) → ℝ :=
  fun k ↦ x ^ (k : ℕ)

/-- Definitional formula for `uniMonomialVec`. -/
theorem uniMonomialVec_def (d : ℕ) (x : ℝ) :
    uniMonomialVec d x = fun k : Fin (d + 1) ↦ x ^ (k : ℕ) := rfl

/-- Component evaluation formula for `uniMonomialVec`. -/
@[simp, grind =] lemma uniMonomialVec_apply (d : ℕ) (x : ℝ) (k : Fin (d + 1)) :
    uniMonomialVec d x k = x ^ (k : ℕ) := rfl

/-- Univariate polynomial `∑ i, ∑ j, C (Q i j) * X ^ (i + j)` associated to a Gram matrix
`Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ` in the canonical monomial basis `[1, x, ..., x^d]`. -/
noncomputable def uniGramPoly {d : ℕ} (Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Polynomial ℝ :=
  ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
    Polynomial.C (Q i j) * Polynomial.X ^ ((i : ℕ) + (j : ℕ))

/-- Definitional formula for `uniGramPoly`. -/
theorem uniGramPoly_def {d : ℕ} (Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    uniGramPoly Q =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        Polynomial.C (Q i j) * Polynomial.X ^ ((i : ℕ) + (j : ℕ)) := rfl

/-- `uniGramPoly` maps the zero matrix to `0`. -/
@[simp] theorem uniGramPoly_zero (d : ℕ) :
    uniGramPoly (0 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) = 0 := by
  simp [uniGramPoly_def]

/-- `uniGramPoly` is additive in the Gram matrix. -/
@[simp] theorem uniGramPoly_add {d : ℕ} (Q₁ Q₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    uniGramPoly (Q₁ + Q₂) = uniGramPoly Q₁ + uniGramPoly Q₂ := by
  simp only [uniGramPoly_def, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- `uniGramPoly` commutes with finite sums of matrices. -/
theorem uniGramPoly_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (Q : ι → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    uniGramPoly (∑ r ∈ s, Q r) = ∑ r ∈ s, uniGramPoly (Q r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, uniGramPoly_add, ih, Finset.sum_insert ha]

/-- Pointwise evaluation of `uniGramPoly Q` equals the quadratic form
`ϕ(x)ᵀ Q ϕ(x)` in the canonical monomial basis `uniMonomialVec d x`. -/
theorem eval_uniGramPoly {d : ℕ} (Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (x : ℝ) :
    (uniGramPoly Q).eval x = dotProduct (uniMonomialVec d x) (Q *ᵥ uniMonomialVec d x) := by
  simp only [uniGramPoly_def, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, dotProduct, Matrix.mulVec, uniMonomialVec_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add]
  ring

/-- Every univariate Gram polynomial of half-degree `d` has degree at most `2 * d`. -/
theorem degree_uniGramPoly_le {d : ℕ} (Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    (uniGramPoly Q).degree ≤ (2 * d : ℕ) := by
  rw [uniGramPoly_def]
  refine (Polynomial.degree_sum_le Finset.univ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (Polynomial.degree_sum_le Finset.univ _).trans (Finset.sup_le fun j _ ↦ ?_)
  exact (Polynomial.degree_C_mul_X_pow_le _ _).trans (WithBot.coe_le_coe.mpr
    ((Nat.add_le_add (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp j.2)).trans_eq
      (two_mul d).symm))

/-- The univariate Gram polynomial of a rank-one outer product `c cᵀ` equals the square of the
polynomial with coefficient vector `c`. -/
theorem uniGramPoly_vecMulVec {d : ℕ} (c : Fin (d + 1) → ℝ) :
    uniGramPoly (Matrix.vecMulVec c c) =
      (∑ i : Fin (d + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) ^ 2 := by
  rw [uniGramPoly_def, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, map_mul, pow_add]
  ring

private lemma posSemidef_finset_sum {ι n : Type*} {s : Finset ι}
    {A : ι → Matrix n n ℝ} (hA : ∀ i ∈ s, (A i).PosSemidef) :
    (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

/-- **Univariate Canonical-Basis Gram PSD Equivalence**: a univariate real polynomial
`p : Polynomial ℝ` is represented as `uniGramPoly Q.toMatrix` for some positive semidefinite
matrix `Q ∈ ProperCone.psdCone (Fin (d + 1))` if and only if `p` is a finite sum of squares of
polynomials each having `degree ≤ d`. -/
theorem exists_mem_psdCone_uniGramPoly_iff {d : ℕ} {p : Polynomial ℝ} :
    (∃ Q ∈ ProperCone.psdCone (Fin (d + 1)), uniGramPoly Q.toMatrix = p) ↔
      ∃ (m : ℕ) (q : Fin m → Polynomial ℝ),
        (∀ r, (q r).degree ≤ (d : ℕ)) ∧ p = ∑ r, q r ^ 2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, hQ_mem, rfl⟩
    have hQ : Q.toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp hQ_mem
    classical
    open scoped MatrixOrder in
    let R := CFC.sqrt Q.toMatrix
    have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q.toMatrix)
    have hR_symm : ∀ i j, R i j = R j i := fun i j ↦ by
      have := congrFun (congrFun hR_psd.isHermitian j) i
      simpa only [Matrix.conjTranspose_apply, star_trivial] using this
    have hRR : R * R = Q.toMatrix := CFC.sqrt_mul_sqrt_self Q.toMatrix hQ.nonneg
    have hQ_eq : Q.toMatrix =
        ∑ r : Fin (d + 1), Matrix.vecMulVec (fun i ↦ R r i) (fun i ↦ R r i) := by
      ext i j
      rw [← hRR, Matrix.mul_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.vecMulVec_apply, hR_symm i r]
    refine ⟨d + 1, fun r ↦ ∑ i : Fin (d + 1), Polynomial.C (R r i) * Polynomial.X ^ (i : ℕ),
      fun r ↦ ?_, ?_⟩
    · refine (Polynomial.degree_sum_le Finset.univ _).trans (Finset.sup_le fun i _ ↦ ?_)
      exact (Polynomial.degree_C_mul_X_pow_le _ _).trans
        (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp i.2))
    · rw [hQ_eq, uniGramPoly_sum]
      exact Finset.sum_congr rfl fun r _ ↦ uniGramPoly_vecMulVec _
  · rintro ⟨m, q, hdeg, rfl⟩
    let c : Fin m → Fin (d + 1) → ℝ := fun r i ↦ (q r).coeff (i : ℕ)
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      ∑ r : Fin m, Matrix.vecMulVec (c r) (c r)
    have hM_psd : M.PosSemidef := posSemidef_finset_sum fun r _ ↦ by
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (c r)
    let Qs : Matrix.SymmFrobenius (Fin (d + 1)) :=
      Matrix.SymmFrobenius.ofIsSymm M (Matrix.isHermitian_iff_isSymm.mp hM_psd.isHermitian)
    refine ⟨Qs, ProperCone.mem_psdCone_iff.mpr
      (by simpa only [Qs, Matrix.SymmFrobenius.toMatrix_ofIsSymm] using hM_psd), ?_⟩
    change uniGramPoly M = _
    rw [uniGramPoly_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [uniGramPoly_vecMulVec]
    have hndeg : (q r).natDegree < d + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le (hdeg r))
    have hqr : q r = ∑ i : Fin (d + 1), Polynomial.C (c r i) * Polynomial.X ^ (i : ℕ) := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (q r) hndeg]
      exact (Fin.sum_univ_eq_sum_range
        (fun k ↦ Polynomial.C ((q r).coeff k) * Polynomial.X ^ k) (d + 1)).symm
    rw [← hqr]

/-- Any univariate polynomial admitting a positive semidefinite Gram matrix in
`ProperCone.psdCone (Fin (d + 1))` evaluates nonnegatively at every real point. -/
theorem eval_nonneg_of_exists_mem_psdCone_uniGramPoly {d : ℕ} {p : Polynomial ℝ}
    (hp : ∃ Q ∈ ProperCone.psdCone (Fin (d + 1)), uniGramPoly Q.toMatrix = p) (x : ℝ) :
    0 ≤ p.eval x := by
  obtain ⟨Q, hQ, rfl⟩ := hp
  rw [eval_uniGramPoly]
  simpa only [star_trivial] using
    (ProperCone.mem_psdCone_iff.mp hQ).dotProduct_mulVec_nonneg (uniMonomialVec d x)

end UnivariateGramSDP

/-! ### Dual measure program, weak and strong duality, and minimizer concentration -/

section MeasurePairing

variable {α : Type*} [MeasurableSpace α]

/-- Bilinear integral pairing `⟨g, μ⟩ = ∫ x, g x ∂μ` between a real-valued function `g : α → ℝ`
and a measure `μ : MeasureTheory.Measure α`. -/
noncomputable def measurePairing (g : α → ℝ) (μ : MeasureTheory.Measure α) : ℝ :=
  ∫ x, g x ∂μ

/-- Definitional formula for `measurePairing`. -/
theorem measurePairing_def (g : α → ℝ) (μ : MeasureTheory.Measure α) :
    measurePairing g μ = ∫ x, g x ∂μ := rfl

/-- Pairing the zero function with any measure yields `0`. -/
@[simp] theorem measurePairing_zero_left (μ : MeasureTheory.Measure α) :
    measurePairing (fun _ : α ↦ (0 : ℝ)) μ = 0 := by
  simp [measurePairing_def]

/-- Pairing any function with the zero measure yields `0`. -/
@[simp] theorem measurePairing_zero_right (g : α → ℝ) :
    measurePairing g (0 : MeasureTheory.Measure α) = 0 := by
  simp [measurePairing_def]

/-- Pairing a constant function `fun _ ↦ c` with `μ` yields `μ.real Set.univ * c`. -/
theorem measurePairing_const (c : ℝ) (μ : MeasureTheory.Measure α) :
    measurePairing (fun _ : α ↦ c) μ = μ.real Set.univ * c := by
  simp [measurePairing_def, smul_eq_mul]

/-- Pairing the constant function `1` with `μ` equals the real total mass `μ.real Set.univ`. -/
@[simp] theorem measurePairing_one (μ : MeasureTheory.Measure α) :
    measurePairing (fun _ : α ↦ (1 : ℝ)) μ = μ.real Set.univ := by
  rw [measurePairing_const, mul_one]

/-- Additivity of `measurePairing` in the integrand for `μ`-integrable functions. -/
theorem measurePairing_add_left {f g : α → ℝ} {μ : MeasureTheory.Measure α}
    (hf : MeasureTheory.Integrable f μ) (hg : MeasureTheory.Integrable g μ) :
    measurePairing (fun x ↦ f x + g x) μ = measurePairing f μ + measurePairing g μ :=
  MeasureTheory.integral_add hf hg

/-- Subtraction linearity of `measurePairing` in the integrand for `μ`-integrable functions. -/
theorem measurePairing_sub_left {f g : α → ℝ} {μ : MeasureTheory.Measure α}
    (hf : MeasureTheory.Integrable f μ) (hg : MeasureTheory.Integrable g μ) :
    measurePairing (fun x ↦ f x - g x) μ = measurePairing f μ - measurePairing g μ :=
  MeasureTheory.integral_sub hf hg

/-- Scalar homogeneity of `measurePairing` in the integrand. -/
theorem measurePairing_smul_left (c : ℝ) (g : α → ℝ) (μ : MeasureTheory.Measure α) :
    measurePairing (fun x ↦ c * g x) μ = c * measurePairing g μ := by
  simpa only [measurePairing_def] using MeasureTheory.integral_const_mul c g

/-- Evaluating `measurePairing` against a Dirac measure `Measure.dirac x` on a space with
measurable singletons recovers `g x`. -/
@[simp, grind =] theorem measurePairing_dirac [MeasurableSingletonClass α] (g : α → ℝ) (x : α) :
    measurePairing g (MeasureTheory.Measure.dirac x) = g x := by
  rw [measurePairing_def, MeasureTheory.integral_dirac]

end MeasurePairing

section DualMeasureProgram

variable {σ : Type*}

/-- Feasible set of measures `μ` on `σ → ℝ` for the dual polynomial optimization measure program on
`X : Set (σ → ℝ)`, consisting of finite measures supported on `X` (`μ Xᶜ = 0`) for which `p` is
integrable and `⟨1, μ⟩ = 1`. -/
def popMeasureFeasible (X : Set (σ → ℝ)) (p : MvPolynomial σ ℝ) :
    Set (MeasureTheory.Measure (σ → ℝ)) :=
  {μ | MeasureTheory.IsFiniteMeasure μ ∧ μ Xᶜ = 0 ∧
    MeasureTheory.Integrable (fun x ↦ MvPolynomial.eval x p) μ ∧
    measurePairing (fun _ ↦ (1 : ℝ)) μ = 1}

/-- Definitional formula for `popMeasureFeasible`. -/
theorem popMeasureFeasible_def (X : Set (σ → ℝ)) (p : MvPolynomial σ ℝ) :
    popMeasureFeasible X p =
      {μ | MeasureTheory.IsFiniteMeasure μ ∧ μ Xᶜ = 0 ∧
        MeasureTheory.Integrable (fun x ↦ MvPolynomial.eval x p) μ ∧
        measurePairing (fun _ ↦ (1 : ℝ)) μ = 1} := rfl

/-- Membership characterization for `popMeasureFeasible`. -/
@[simp, grind =] theorem mem_popMeasureFeasible_iff {X : Set (σ → ℝ)} {p : MvPolynomial σ ℝ}
    {μ : MeasureTheory.Measure (σ → ℝ)} :
    μ ∈ popMeasureFeasible X p ↔
      MeasureTheory.IsFiniteMeasure μ ∧ μ Xᶜ = 0 ∧
        MeasureTheory.Integrable (fun x ↦ MvPolynomial.eval x p) μ ∧
        measurePairing (fun _ ↦ (1 : ℝ)) μ = 1 := Iff.rfl

/-- **Probability-Measure Characterization of Dual Feasibility**: a measure `μ` belongs to
`popMeasureFeasible X p` if and only if `μ` is a probability measure supported on `X` (`μ Xᶜ = 0`)
with respect to which `eval · p` is integrable. -/
theorem mem_popMeasureFeasible_iff_isProbabilityMeasure {X : Set (σ → ℝ)} {p : MvPolynomial σ ℝ}
    {μ : MeasureTheory.Measure (σ → ℝ)} :
    μ ∈ popMeasureFeasible X p ↔
      MeasureTheory.IsProbabilityMeasure μ ∧ μ Xᶜ = 0 ∧
        MeasureTheory.Integrable (fun x ↦ MvPolynomial.eval x p) μ := by
  rw [mem_popMeasureFeasible_iff, measurePairing_one]
  refine ⟨fun ⟨_, hnull, hint, hmass⟩ ↦ ?_, fun ⟨hprob, hnull, hint⟩ ↦ ?_⟩
  · rw [MeasureTheory.measureReal_def, ENNReal.toReal_eq_one_iff] at hmass
    exact ⟨⟨hmass⟩, hnull, hint⟩
  · have := hprob
    refine ⟨inferInstance, hnull, hint, ?_⟩
    simp [MeasureTheory.measureReal_def]

/-- Optimal value in `EReal` of the dual measure program on `X : Set (σ → ℝ)` for
`p : MvPolynomial σ ℝ`. -/
noncomputable def popMeasureOptVal (X : Set (σ → ℝ)) (p : MvPolynomial σ ℝ) : EReal :=
  sInf ((fun μ ↦ (measurePairing (fun x ↦ MvPolynomial.eval x p) μ : EReal)) ''
    popMeasureFeasible X p)

/-- Definitional formula for `popMeasureOptVal`. -/
theorem popMeasureOptVal_def (X : Set (σ → ℝ)) (p : MvPolynomial σ ℝ) :
    popMeasureOptVal X p =
      sInf ((fun μ ↦ (measurePairing (fun x ↦ MvPolynomial.eval x p) μ : EReal)) ''
        popMeasureFeasible X p) := rfl

/-- If `μ ∈ popMeasureFeasible X p` and `c : ℝ` bounds `eval x p` from below for all `x ∈ X`, then
`c ≤ measurePairing (fun x ↦ eval x p) μ`. -/
theorem le_measurePairing_of_forall_mem_le {X : Set (σ → ℝ)} {p : MvPolynomial σ ℝ}
    {μ : MeasureTheory.Measure (σ → ℝ)} (hμ : μ ∈ popMeasureFeasible X p) {c : ℝ}
    (hc : ∀ x ∈ X, c ≤ MvPolynomial.eval x p) :
    c ≤ measurePairing (fun x ↦ MvPolynomial.eval x p) μ := by
  obtain ⟨hprob, hnull, hint⟩ := mem_popMeasureFeasible_iff_isProbabilityMeasure.mp hμ
  have := hprob
  have hae : (fun _ : σ → ℝ ↦ c) ≤ᵐ[μ] (fun x ↦ MvPolynomial.eval x p) := by
    rw [Filter.EventuallyLE, MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null (fun x hx ↦ ?_) hnull
    exact fun hxX ↦ hx (hc x hxX)
  have hle := MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const c) hint hae
  simpa only [MeasureTheory.integral_const, MeasureTheory.measureReal_def,
    MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul, measurePairing_def] using hle

/-- **Weak POP–Measure Duality (Unconstrained SOS)**: for any domain `X : Set (σ → ℝ)` and
polynomial `p : MvPolynomial σ ℝ`, the global SOS optimal value is bounded above by the dual
measure optimal value `popMeasureOptVal X p`. -/
theorem popSOSOptVal_le_popMeasureOptVal (X : Set (σ → ℝ)) (p : MvPolynomial σ ℝ) :
    popSOSOptVal p ≤ popMeasureOptVal X p := by
  rw [popSOSOptVal_def, popMeasureOptVal_def]
  refine sSup_le ?_
  rintro _ ⟨lam, hlam, rfl⟩
  refine le_sInf ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact EReal.coe_le_coe_iff.mpr
    (le_measurePairing_of_forall_mem_le hμ fun x _ ↦ le_eval_of_mem_popSOSFeasible hlam x)

/-- **Weak POP–Measure Duality (Bounded-Degree SOS)**: for any half-degree `d : ℕ`, domain
`X : Set (σ → ℝ)`, and polynomial `p : MvPolynomial σ ℝ`,
`popBoundedSOSOptVal d p ≤ popMeasureOptVal X p`. -/
theorem popBoundedSOSOptVal_le_popMeasureOptVal (d : ℕ) (X : Set (σ → ℝ))
    (p : MvPolynomial σ ℝ) :
    popBoundedSOSOptVal d p ≤ popMeasureOptVal X p :=
  (popBoundedSOSOptVal_le_popSOSOptVal d p).trans (popSOSOptVal_le_popMeasureOptVal X p)

/-- **Weak POP–Measure Duality (Semialgebraic Quadratic Module)**: for any generator set
`G : Set (MvPolynomial σ ℝ)` and polynomial `p : MvPolynomial σ ℝ`,
`popQuadModOptVal G p ≤ popMeasureOptVal (MvPolynomial.basicClosedSet G) p`. -/
theorem popQuadModOptVal_le_popMeasureOptVal (G : Set (MvPolynomial σ ℝ))
    (p : MvPolynomial σ ℝ) :
    popQuadModOptVal G p ≤ popMeasureOptVal (MvPolynomial.basicClosedSet G) p := by
  rw [popQuadModOptVal_def, popMeasureOptVal_def]
  refine sSup_le ?_
  rintro _ ⟨lam, hlam, rfl⟩
  refine le_sInf ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact EReal.coe_le_coe_iff.mpr
    (le_measurePairing_of_forall_mem_le hμ fun _ hx ↦ le_eval_of_mem_popQuadModFeasible hlam hx)

end DualMeasureProgram

section DualInfimumAndConcentration

variable {σ : Type*} [Finite σ]

/-- For every point `x ∈ X`, the Dirac probability measure `Measure.dirac x` belongs to
`popMeasureFeasible X p`. -/
theorem dirac_mem_popMeasureFeasible {X : Set (σ → ℝ)} (p : MvPolynomial σ ℝ) {x : σ → ℝ}
    (hx : x ∈ X) :
    MeasureTheory.Measure.dirac x ∈ popMeasureFeasible X p := by
  rw [mem_popMeasureFeasible_iff_isProbabilityMeasure]
  refine ⟨inferInstance, ?_, MeasureTheory.integrable_dirac (by simp)⟩
  rw [MeasureTheory.Measure.dirac_apply, Set.indicator_of_notMem (by simpa using hx)]

/-- Evaluating the dual objective `measurePairing (eval · p)` at `Measure.dirac x` recovers
`eval x p`. -/
theorem measurePairing_eval_dirac (p : MvPolynomial σ ℝ) (x : σ → ℝ) :
    measurePairing (fun z : σ → ℝ ↦ MvPolynomial.eval z p) (MeasureTheory.Measure.dirac x) =
      MvPolynomial.eval x p :=
  measurePairing_dirac _ x

/-- **Exact Dual Infimum Identity**: over finitely many variables, the dual measure program optimal
value `popMeasureOptVal X p` equals the pointwise `EReal` infimum of `eval · p` over `X`
(unconditionally for empty, bounded-below, and unbounded-below `X`). -/
theorem popMeasureOptVal_eq_sInf_eval (X : Set (σ → ℝ)) (p : MvPolynomial σ ℝ) :
    popMeasureOptVal X p = sInf ((fun x : σ → ℝ ↦ (MvPolynomial.eval x p : EReal)) '' X) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    change popMeasureOptVal X p ≤ (MvPolynomial.eval x p : EReal)
    rw [popMeasureOptVal_def, ← measurePairing_eval_dirac p x]
    exact sInf_le ⟨MeasureTheory.Measure.dirac x, dirac_mem_popMeasureFeasible p hx, rfl⟩
  · rw [popMeasureOptVal_def]
    refine le_sInf ?_
    rintro _ ⟨μ, hμ, rfl⟩
    have hne : X.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      obtain ⟨hprob, hnull, -⟩ := mem_popMeasureFeasible_iff_isProbabilityMeasure.mp hμ
      have := hprob
      rw [hempty, Set.compl_empty, MeasureTheory.measure_univ] at hnull
      exact one_ne_zero hnull
    have hv_le : ∀ x ∈ X,
        sInf ((fun z : σ → ℝ ↦ (MvPolynomial.eval z p : EReal)) '' X) ≤
          (MvPolynomial.eval x p : EReal) :=
      fun x hx ↦ sInf_le ⟨x, hx, rfl⟩
    rcases eq_bot_or_bot_lt
        (sInf ((fun z : σ → ℝ ↦ (MvPolynomial.eval z p : EReal)) '' X)) with hbot | hbot_lt
    · rw [hbot]
      exact bot_le
    · obtain ⟨x₀, hx₀⟩ := hne
      have hlt_top : sInf ((fun z : σ → ℝ ↦ (MvPolynomial.eval z p : EReal)) '' X) < ⊤ :=
        (hv_le x₀ hx₀).trans_lt (EReal.coe_lt_top _)
      lift sInf ((fun z : σ → ℝ ↦ (MvPolynomial.eval z p : EReal)) '' X) to ℝ using
        ⟨hlt_top.ne, hbot_lt.ne'⟩ with m
      exact EReal.coe_le_coe_iff.mpr (le_measurePairing_of_forall_mem_le hμ fun x hx ↦
        EReal.coe_le_coe_iff.mp (hv_le x hx))

/-- If `xStar ∈ X` minimizes `eval · p` on `X`, then `popMeasureOptVal X p` equals `eval xStar p`
and is attained by `Measure.dirac xStar`. -/
theorem popMeasureOptVal_eq_eval_of_min {X : Set (σ → ℝ)} {p : MvPolynomial σ ℝ} {xStar : σ → ℝ}
    (hxStar : xStar ∈ X) (hmin : ∀ x ∈ X, MvPolynomial.eval xStar p ≤ MvPolynomial.eval x p) :
    popMeasureOptVal X p = (MvPolynomial.eval xStar p : EReal) := by
  rw [popMeasureOptVal_eq_sInf_eval]
  refine le_antisymm (sInf_le ⟨xStar, hxStar, rfl⟩) (le_sInf ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hmin x hx)

end DualInfimumAndConcentration

section MinimizerConcentration

variable {σ : Type*}

/-- **Probability-Density Concentration over Minimizers**: if `eval xStar p ≤ eval x p` for all
`x ∈ X`, then any dual-feasible measure `μ ∈ popMeasureFeasible X p` attains objective value
`eval xStar p` if and only if `eval x p = eval xStar p` holds `μ`-almost everywhere. -/
theorem measurePairing_eq_min_iff_ae_eq {X : Set (σ → ℝ)} {p : MvPolynomial σ ℝ} {xStar : σ → ℝ}
    (hmin : ∀ x ∈ X, MvPolynomial.eval xStar p ≤ MvPolynomial.eval x p)
    {μ : MeasureTheory.Measure (σ → ℝ)} (hμ : μ ∈ popMeasureFeasible X p) :
    measurePairing (fun x ↦ MvPolynomial.eval x p) μ = MvPolynomial.eval xStar p ↔
      ∀ᵐ x ∂μ, MvPolynomial.eval x p = MvPolynomial.eval xStar p := by
  obtain ⟨hprob, hnull, hint⟩ := mem_popMeasureFeasible_iff_isProbabilityMeasure.mp hμ
  have := hprob
  have hae_le : (fun _ : σ → ℝ ↦ MvPolynomial.eval xStar p) ≤ᵐ[μ]
      (fun x ↦ MvPolynomial.eval x p) := by
    rw [Filter.EventuallyLE, MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null (fun x hx ↦ ?_) hnull
    exact fun hxX ↦ hx (hmin x hxX)
  have hc_int : ∫ _ : σ → ℝ, MvPolynomial.eval xStar p ∂μ = MvPolynomial.eval xStar p := by
    simp [MeasureTheory.measureReal_def]
  have hiff := MeasureTheory.integral_eq_iff_of_ae_le
    (MeasureTheory.integrable_const (MvPolynomial.eval xStar p)) hint hae_le
  rw [hc_int] at hiff
  rw [measurePairing_def, eq_comm, hiff]
  exact ⟨fun h ↦ Filter.EventuallyEq.symm h, fun h ↦ Filter.EventuallyEq.symm h⟩

/-- For a global minimizer `xStar ∈ X` of `eval · p` on `X`, a dual-feasible measure
`μ ∈ popMeasureFeasible X p` achieves `popMeasureOptVal X p` if and only if `eval · p` equals
`eval xStar p` `μ`-almost everywhere. -/
theorem coe_measurePairing_eq_popMeasureOptVal_iff_ae_eq [Finite σ]
    {X : Set (σ → ℝ)} {p : MvPolynomial σ ℝ} {xStar : σ → ℝ} (hxStar : xStar ∈ X)
    (hmin : ∀ x ∈ X, MvPolynomial.eval xStar p ≤ MvPolynomial.eval x p)
    {μ : MeasureTheory.Measure (σ → ℝ)} (hμ : μ ∈ popMeasureFeasible X p) :
    (measurePairing (fun x ↦ MvPolynomial.eval x p) μ : EReal) = popMeasureOptVal X p ↔
      ∀ᵐ x ∂μ, MvPolynomial.eval x p = MvPolynomial.eval xStar p := by
  rw [popMeasureOptVal_eq_eval_of_min hxStar hmin, EReal.coe_eq_coe_iff]
  exact measurePairing_eq_min_iff_ae_eq hmin hμ

end MinimizerConcentration

section BoxStrongDuality

variable {σ : Type*}

/-- Polynomial generator set `{X i - C (a i) | i} ∪ {C (b i) - X i | i}` cutting out the compact
coordinate box `{x : σ → ℝ | ∀ i, a i ≤ x i ∧ x i ≤ b i}`. -/
noncomputable def boxGeneratorSet (a b : σ → ℝ) : Set (MvPolynomial σ ℝ) :=
  (Set.range fun i : σ ↦ MvPolynomial.X i - MvPolynomial.C (a i)) ∪
    (Set.range fun i : σ ↦ MvPolynomial.C (b i) - MvPolynomial.X i)

/-- Definitional formula for `boxGeneratorSet`. -/
theorem boxGeneratorSet_def (a b : σ → ℝ) :
    boxGeneratorSet a b =
      (Set.range fun i : σ ↦ MvPolynomial.X i - MvPolynomial.C (a i)) ∪
        (Set.range fun i : σ ↦ MvPolynomial.C (b i) - MvPolynomial.X i) := rfl

/-- Membership in `MvPolynomial.basicClosedSet (boxGeneratorSet a b)` means `a i ≤ x i ≤ b i` for
every coordinate `i : σ`. -/
@[grind =] theorem mem_basicClosedSet_boxGeneratorSet_iff {a b x : σ → ℝ} :
    x ∈ MvPolynomial.basicClosedSet (boxGeneratorSet a b) ↔ ∀ i : σ, a i ≤ x i ∧ x i ≤ b i := by
  rw [boxGeneratorSet_def, MvPolynomial.basicClosedSet_union, Set.mem_inter_iff,
    MvPolynomial.mem_basicClosedSet_iff, MvPolynomial.mem_basicClosedSet_iff]
  refine ⟨fun ⟨h1, h2⟩ i ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · have ha := h1 _ ⟨i, rfl⟩
    have hb := h2 _ ⟨i, rfl⟩
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at ha hb
    exact ⟨by linarith, by linarith⟩
  · rintro _ ⟨i, rfl⟩
    have hi := (h i).1
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    linarith
  · rintro _ ⟨i, rfl⟩
    have hi := (h i).2
    simp only [map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
    linarith

/-- Whenever `∀ i, a i ≤ b i`, the coordinate box
`MvPolynomial.basicClosedSet (boxGeneratorSet a b)` is nonempty. -/
theorem nonempty_basicClosedSet_boxGeneratorSet {a b : σ → ℝ} (hab : ∀ i, a i ≤ b i) :
    (MvPolynomial.basicClosedSet (boxGeneratorSet a b)).Nonempty :=
  ⟨a, mem_basicClosedSet_boxGeneratorSet_iff.mpr fun i ↦ ⟨le_rfl, hab i⟩⟩

/-- **Strong POP–Measure Duality on Compact Semialgebraic Subsets of Coordinate Boxes**: over
finitely many variables, if `G : Set (MvPolynomial σ ℝ)` contains box constraints
`X i - C (a i)` and `C (b i) - X i` for all `i : σ` and `MvPolynomial.basicClosedSet G` is
nonempty, then strong duality holds with zero duality gap:
`popQuadModOptVal G p = popMeasureOptVal (MvPolynomial.basicClosedSet G) p`. -/
theorem popQuadModOptVal_eq_popMeasureOptVal_of_box_bounds [Finite σ]
    {G : Set (MvPolynomial σ ℝ)} {a b : σ → ℝ}
    (ha : ∀ i, MvPolynomial.X i - MvPolynomial.C (a i) ∈ G)
    (hb : ∀ i, MvPolynomial.C (b i) - MvPolynomial.X i ∈ G)
    (hne : (MvPolynomial.basicClosedSet G).Nonempty) (p : MvPolynomial σ ℝ) :
    popQuadModOptVal G p = popMeasureOptVal (MvPolynomial.basicClosedSet G) p := by
  refine le_antisymm (popQuadModOptVal_le_popMeasureOptVal G p) ?_
  have harch := Optimization.SumOfSquares.isArchimedeanQuadraticModule_of_box_bounds ha hb
  have hcomp : IsCompact (MvPolynomial.basicClosedSet G) := by
    rw [← MvPolynomial.basicClosedSet_quadraticModuleClosure]
    exact harch.isCompact_basicClosedSet
  obtain ⟨xStar, hxStar, hmin⟩ :=
    hcomp.exists_isMinOn hne (MvPolynomial.continuous_eval p).continuousOn
  have hmin' : ∀ x ∈ MvPolynomial.basicClosedSet G,
      MvPolynomial.eval xStar p ≤ MvPolynomial.eval x p :=
    fun x hx ↦ hmin hx
  rw [popMeasureOptVal_eq_eval_of_min hxStar hmin']
  have hsub_le : ∀ ε : ℝ, 0 < ε →
      ((MvPolynomial.eval xStar p - ε : ℝ) : EReal) ≤ popQuadModOptVal G p := fun ε hε ↦ by
    have hmem : MvPolynomial.eval xStar p - ε ∈ popQuadModFeasible G p := by
      rw [mem_popQuadModFeasible_iff]
      refine Optimization.SumOfSquares.mem_quadraticModuleClosure_of_box_bounds_of_forall_eval_pos
        ha hb fun x hx ↦ ?_
      have hxle := hmin' x hx
      simp only [map_sub, MvPolynomial.eval_C]
      linarith
    rw [popQuadModOptVal_def]
    exact le_sSup ⟨MvPolynomial.eval xStar p - ε, hmem, rfl⟩
  rcases eq_bot_or_bot_lt (popQuadModOptVal G p) with hbot | hbot_lt
  · have h1 := hsub_le 1 zero_lt_one
    rw [hbot] at h1
    exact absurd h1 (not_le_of_gt (EReal.bot_lt_coe _))
  · rcases eq_top_or_lt_top (popQuadModOptVal G p) with htop | hlt_top
    · rw [htop]
      exact le_top
    · lift popQuadModOptVal G p to ℝ using ⟨hlt_top.ne, hbot_lt.ne'⟩ with m
      refine EReal.coe_le_coe_iff.mpr ?_
      by_contra hlt
      push Not at hlt
      let ε : ℝ := (MvPolynomial.eval xStar p - m) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hle := EReal.coe_le_coe_iff.mp (hsub_le ε hε)
      dsimp [ε] at hle
      linarith

/-- **Strong POP–Measure Duality on Compact Coordinate Boxes**: for any coordinate box
`a ≤ b` in `σ → ℝ` (`[Finite σ]`) and any polynomial `p : MvPolynomial σ ℝ`,
`popQuadModOptVal (boxGeneratorSet a b) p =
  popMeasureOptVal (MvPolynomial.basicClosedSet (boxGeneratorSet a b)) p`. -/
theorem popQuadModOptVal_boxGeneratorSet [Finite σ] {a b : σ → ℝ} (hab : ∀ i, a i ≤ b i)
    (p : MvPolynomial σ ℝ) :
    popQuadModOptVal (boxGeneratorSet a b) p =
      popMeasureOptVal (MvPolynomial.basicClosedSet (boxGeneratorSet a b)) p :=
  popQuadModOptVal_eq_popMeasureOptVal_of_box_bounds (G := boxGeneratorSet a b) (a := a) (b := b)
    (fun i ↦ Set.mem_union_left _ ⟨i, rfl⟩)
    (fun i ↦ Set.mem_union_right _ ⟨i, rfl⟩)
    (nonempty_basicClosedSet_boxGeneratorSet hab) p

end BoxStrongDuality

/-! ### Degree-8 bivariate benchmark polynomial with four double zeros -/

section FourDoubleZerosBenchmark

/-- Synthetic bivariate benchmark polynomial of degree 8 in `MvPolynomial (Fin 2) ℝ` with four
double zeros at `(±1, ±1)`:
`((X 0 - 1)^2 + (X 1 - 1)^2) * ((X 0 - 1)^2 + (X 1 + 1)^2) *
 ((X 0 + 1)^2 + (X 1 - 1)^2) * ((X 0 + 1)^2 + (X 1 + 1)^2)`. -/
noncomputable def fourDoubleZerosPoly : MvPolynomial (Fin 2) ℝ :=
  ((MvPolynomial.X 0 - 1) ^ 2 + (MvPolynomial.X 1 - 1) ^ 2) *
    ((MvPolynomial.X 0 - 1) ^ 2 + (MvPolynomial.X 1 + 1) ^ 2) *
    ((MvPolynomial.X 0 + 1) ^ 2 + (MvPolynomial.X 1 - 1) ^ 2) *
    ((MvPolynomial.X 0 + 1) ^ 2 + (MvPolynomial.X 1 + 1) ^ 2)

/-- Definitional formula for `fourDoubleZerosPoly`. -/
theorem fourDoubleZerosPoly_def :
    fourDoubleZerosPoly =
      ((MvPolynomial.X 0 - 1) ^ 2 + (MvPolynomial.X 1 - 1) ^ 2) *
        ((MvPolynomial.X 0 - 1) ^ 2 + (MvPolynomial.X 1 + 1) ^ 2) *
        ((MvPolynomial.X 0 + 1) ^ 2 + (MvPolynomial.X 1 - 1) ^ 2) *
        ((MvPolynomial.X 0 + 1) ^ 2 + (MvPolynomial.X 1 + 1) ^ 2) := rfl

/-- Pointwise evaluation formula for `fourDoubleZerosPoly`. -/
@[simp, grind =] theorem eval_fourDoubleZerosPoly (x : Fin 2 → ℝ) :
    MvPolynomial.eval x fourDoubleZerosPoly =
      ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2) * ((x 0 - 1) ^ 2 + (x 1 + 1) ^ 2) *
        ((x 0 + 1) ^ 2 + (x 1 - 1) ^ 2) * ((x 0 + 1) ^ 2 + (x 1 + 1) ^ 2) := by
  simp [fourDoubleZerosPoly_def]

private lemma fourDoubleZerosPoly_eq_monomials :
    fourDoubleZerosPoly =
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 8 +
        MvPolynomial.C 4 * MvPolynomial.X 0 ^ 6 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C 6 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4 +
        MvPolynomial.C 4 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 6 +
        MvPolynomial.X 1 ^ 8 +
        MvPolynomial.C 8 * MvPolynomial.X 0 ^ 4 -
        MvPolynomial.C 48 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C 8 * MvPolynomial.X 1 ^ 4 + MvPolynomial.C 16 := by
  rw [fourDoubleZerosPoly_def]
  simp only [map_ofNat]
  ring

private lemma totalDegree_linear_shift_le (i : Fin 2) (c : ℝ) :
    (MvPolynomial.X i + MvPolynomial.C c : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))

private lemma totalDegree_sub_le_max {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  have hneg : (-q).totalDegree ≤ q.totalDegree := by
    have hq : -q = MvPolynomial.C (-1 : ℝ) * q := by simp
    rw [hq]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add])
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add p (-q)).trans (max_le_max_left p.totalDegree hneg)

/-- Explicit bounded-degree sum-of-squares certificate of half-degree `4` for
`fourDoubleZerosPoly` via iterated Brahmagupta–Fibonacci two-square composition. -/
theorem isBoundedDegreeSOS_fourDoubleZerosPoly :
    Optimization.SumOfSquares.IsBoundedDegreeSOS 4 fourDoubleZerosPoly := by
  let A₁ : MvPolynomial (Fin 2) ℝ :=
    (MvPolynomial.X 0 + MvPolynomial.C (-1)) ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C 1
  let B₁ : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C 2 * (MvPolynomial.X 0 + MvPolynomial.C (-1))
  let A₂ : MvPolynomial (Fin 2) ℝ :=
    (MvPolynomial.X 0 + MvPolynomial.C 1) ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C 1
  let B₂ : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C 2 * (MvPolynomial.X 0 + MvPolynomial.C 1)
  let H₁ : MvPolynomial (Fin 2) ℝ := A₁ * A₂ + B₁ * B₂
  let H₂ : MvPolynomial (Fin 2) ℝ := A₁ * B₂ - B₁ * A₂
  have hA₁ : A₁.totalDegree ≤ 2 := by
    refine (totalDegree_sub_le_max _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ 2).trans
        (Nat.mul_le_mul_left 2 (totalDegree_linear_shift_le 0 (-1)))
    · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp)
  have hA₂ : A₂.totalDegree ≤ 2 := by
    refine (totalDegree_sub_le_max _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ 2).trans
        (Nat.mul_le_mul_left 2 (totalDegree_linear_shift_le 0 1))
    · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp)
  have hB₁ : B₁.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_mul _ _).trans
      (by simpa using totalDegree_linear_shift_le 0 (-1))
  have hB₂ : B₂.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_mul _ _).trans
      (by simpa using totalDegree_linear_shift_le 0 1)
  have hH₁ : H₁.totalDegree ≤ 4 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hA₁ hA₂)
    · exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add hB₁ hB₂).trans (by decide))
  have hH₂ : H₂.totalDegree ≤ 4 := by
    refine (totalDegree_sub_le_max _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add hA₁ hB₂).trans (by decide))
    · exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add hB₁ hA₂).trans (by decide))
  have hid : fourDoubleZerosPoly = H₁ ^ 2 + H₂ ^ 2 := by
    dsimp [H₁, H₂, A₁, B₁, A₂, B₂]
    rw [fourDoubleZerosPoly_def]
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [hid]
  exact (Optimization.SumOfSquares.isBoundedDegreeSOS_sq hH₁).add
    (Optimization.SumOfSquares.isBoundedDegreeSOS_sq hH₂)

private lemma natDegree_aeval_le_totalDegree {σ : Type*} (v : σ → Polynomial ℝ)
    (hv : ∀ i, (v i).natDegree ≤ 1) (q : MvPolynomial σ ℝ) :
    (MvPolynomial.aeval v q).natDegree ≤ q.totalDegree := by
  classical
  conv_lhs => rw [q.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le q.support _).trans (Finset.sup_le fun s hs ↦ ?_)
  change (MvPolynomial.aeval v (MvPolynomial.monomial s (q.coeff s))).natDegree ≤ q.totalDegree
  rw [MvPolynomial.aeval_monomial]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Finsupp.prod]
  refine ((Polynomial.natDegree_prod_le s.support _).trans ?_).trans
    (MvPolynomial.le_totalDegree hs)
  calc ∑ i ∈ s.support, (v i ^ s i).natDegree
      ≤ ∑ i ∈ s.support, s i * (v i).natDegree :=
        Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_pow_le
    _ ≤ ∑ i ∈ s.support, s i * 1 :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (s i) (hv i)
    _ = s.degree := by
        simp only [mul_one]
        rfl

private lemma natDegree_quadShift_eq_two (c : ℝ) :
    ((Polynomial.X + Polynomial.C c : Polynomial ℝ) ^ 2 + 1).natDegree = 2 ∧
      ((Polynomial.X + Polynomial.C c : Polynomial ℝ) ^ 2 + 1) ≠ 0 := by
  let q : Polynomial ℝ := (Polynomial.X + Polynomial.C c) ^ 2 + 1
  have hq_eq : q = Polynomial.X ^ 2 + Polynomial.C (2 * c) * Polynomial.X +
      Polynomial.C (c ^ 2 + 1) := by
    dsimp [q]
    have h1 : Polynomial.C (c ^ 2 + 1) = Polynomial.C c ^ 2 + 1 := by
      rw [map_add, map_pow, map_one]
    have h2 : Polynomial.C (2 * c) = 2 * Polynomial.C c := by
      rw [map_mul, map_ofNat]
    rw [h1, h2]
    ring
  have hcoeff : q.coeff 2 = 1 := by
    rw [hq_eq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C_of_ne_zero (by decide : (2 : ℕ) ≠ 0)]
    simp
  have hne : q ≠ 0 := fun h0 ↦ by simp [h0] at hcoeff
  have hle : q.natDegree ≤ 2 := by
    dsimp [q]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    calc ((Polynomial.X + Polynomial.C c : Polynomial ℝ) ^ 2).natDegree
        ≤ 2 * (Polynomial.X + Polynomial.C c : Polynomial ℝ).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ 2 * 1 := Nat.mul_le_mul_left 2
          ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp)))
      _ = 2 := rfl
  have hge : 2 ≤ q.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
  exact ⟨le_antisymm hle hge, hne⟩

/-- The benchmark polynomial `fourDoubleZerosPoly` has exact total degree `8`. -/
theorem totalDegree_fourDoubleZerosPoly : fourDoubleZerosPoly.totalDegree = 8 := by
  refine le_antisymm isBoundedDegreeSOS_fourDoubleZerosPoly.totalDegree_le ?_
  let v : Fin 2 → Polynomial ℝ := ![Polynomial.X, 0]
  have hv : ∀ i : Fin 2, (v i).natDegree ≤ 1 := fun i ↦ by
    fin_cases i <;> simp [v]
  let qm : Polynomial ℝ := (Polynomial.X + Polynomial.C (-1)) ^ 2 + 1
  let qp : Polynomial ℝ := (Polynomial.X + Polynomial.C 1) ^ 2 + 1
  obtain ⟨hqm_deg, hqm_ne⟩ := natDegree_quadShift_eq_two (-1)
  obtain ⟨hqp_deg, hqp_ne⟩ := natDegree_quadShift_eq_two 1
  have haev : MvPolynomial.aeval v fourDoubleZerosPoly = qm * qm * qp * qp := by
    dsimp [qm, qp, v]
    rw [fourDoubleZerosPoly_def]
    simp [sub_eq_add_neg]
  have hdeg8 : (MvPolynomial.aeval v fourDoubleZerosPoly).natDegree = 8 := by
    rw [haev, Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero hqm_ne hqm_ne) hqp_ne) hqp_ne,
      Polynomial.natDegree_mul (mul_ne_zero hqm_ne hqm_ne) hqp_ne,
      Polynomial.natDegree_mul hqm_ne hqm_ne, hqm_deg, hqp_deg]
  exact hdeg8 ▸ natDegree_aeval_le_totalDegree v hv fourDoubleZerosPoly

private lemma sq_add_sq_eq_zero_iff (a b : ℝ) : a ^ 2 + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  ring

/-- Exact zero-locus characterization of `fourDoubleZerosPoly`: `eval x fourDoubleZerosPoly = 0`
if and only if `x 0 ∈ {1, -1}` and `x 1 ∈ {1, -1}`. -/
theorem eval_fourDoubleZerosPoly_eq_zero_iff (x : Fin 2 → ℝ) :
    MvPolynomial.eval x fourDoubleZerosPoly = 0 ↔
      (x 0 = 1 ∨ x 0 = -1) ∧ (x 1 = 1 ∨ x 1 = -1) := by
  rw [eval_fourDoubleZerosPoly]
  simp only [mul_eq_zero, sq_add_sq_eq_zero_iff, sub_eq_zero]
  have h1 : x 1 + 1 = 0 ↔ x 1 = -1 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have h0 : x 0 + 1 = 0 ↔ x 0 = -1 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp only [h0, h1]
  tauto

private lemma pderiv_zero_fourDoubleZerosPoly :
    MvPolynomial.pderiv (0 : Fin 2) fourDoubleZerosPoly =
      MvPolynomial.C 8 * MvPolynomial.X 0 ^ 7 +
        MvPolynomial.C 24 * MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C 24 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 4 +
        MvPolynomial.C 8 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 6 +
        MvPolynomial.C 32 * MvPolynomial.X 0 ^ 3 -
        MvPolynomial.C 96 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
  rw [fourDoubleZerosPoly_eq_monomials]
  simp only [map_add, map_sub, MvPolynomial.pderiv_C, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_apply, Fin.isValue,
    one_ne_zero, ↓reduceIte]
  simp only [map_ofNat]
  ring

private lemma pderiv_one_fourDoubleZerosPoly :
    MvPolynomial.pderiv (1 : Fin 2) fourDoubleZerosPoly =
      MvPolynomial.C 8 * MvPolynomial.X 0 ^ 6 * MvPolynomial.X 1 +
        MvPolynomial.C 24 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 3 +
        MvPolynomial.C 24 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 5 +
        MvPolynomial.C 8 * MvPolynomial.X 1 ^ 7 -
        MvPolynomial.C 96 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        MvPolynomial.C 32 * MvPolynomial.X 1 ^ 3 := by
  rw [fourDoubleZerosPoly_eq_monomials]
  simp only [map_add, map_sub, MvPolynomial.pderiv_C, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_apply, Fin.isValue,
    zero_ne_one, ↓reduceIte]
  simp only [map_ofNat]
  ring

/-- At each of the four zeros `(±1, ±1)`, all first partial derivatives of `fourDoubleZerosPoly`
vanish. -/
theorem eval_pderiv_fourDoubleZerosPoly_eq_zero {x : Fin 2 → ℝ}
    (hx : (x 0 = 1 ∨ x 0 = -1) ∧ (x 1 = 1 ∨ x 1 = -1)) (i : Fin 2) :
    MvPolynomial.eval x (MvPolynomial.pderiv i fourDoubleZerosPoly) = 0 := by
  fin_cases i
  · change MvPolynomial.eval x (MvPolynomial.pderiv 0 fourDoubleZerosPoly) = 0
    rw [pderiv_zero_fourDoubleZerosPoly]
    rcases hx with ⟨h0 | h0, h1 | h1⟩ <;> simp [h0, h1] <;> norm_num
  · change MvPolynomial.eval x (MvPolynomial.pderiv 1 fourDoubleZerosPoly) = 0
    rw [pderiv_one_fourDoubleZerosPoly]
    rcases hx with ⟨h0 | h0, h1 | h1⟩ <;> simp [h0, h1] <;> norm_num

private lemma pderiv_zero_zero_fourDoubleZerosPoly :
    MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.pderiv (0 : Fin 2) fourDoubleZerosPoly) =
      MvPolynomial.C 56 * MvPolynomial.X 0 ^ 6 +
        MvPolynomial.C 120 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C 72 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 +
        MvPolynomial.C 8 * MvPolynomial.X 1 ^ 6 +
        MvPolynomial.C 96 * MvPolynomial.X 0 ^ 2 -
        MvPolynomial.C 96 * MvPolynomial.X 1 ^ 2 := by
  rw [pderiv_zero_fourDoubleZerosPoly]
  simp only [map_add, map_sub, MvPolynomial.pderiv_C, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_apply, Fin.isValue,
    one_ne_zero, ↓reduceIte]
  simp only [map_ofNat]
  ring

private lemma pderiv_zero_one_fourDoubleZerosPoly :
    MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.pderiv (1 : Fin 2) fourDoubleZerosPoly) =
      MvPolynomial.C 48 * MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 +
        MvPolynomial.C 96 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3 +
        MvPolynomial.C 48 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 5 -
        MvPolynomial.C 192 * MvPolynomial.X 0 * MvPolynomial.X 1 := by
  rw [pderiv_one_fourDoubleZerosPoly]
  simp only [map_add, map_sub, MvPolynomial.pderiv_C, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_apply, Fin.isValue,
    one_ne_zero, ↓reduceIte]
  simp only [map_ofNat]
  ring

private lemma pderiv_one_one_fourDoubleZerosPoly :
    MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.pderiv (1 : Fin 2) fourDoubleZerosPoly) =
      MvPolynomial.C 8 * MvPolynomial.X 0 ^ 6 +
        MvPolynomial.C 72 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C 120 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 +
        MvPolynomial.C 56 * MvPolynomial.X 1 ^ 6 -
        MvPolynomial.C 96 * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C 96 * MvPolynomial.X 1 ^ 2 := by
  rw [pderiv_one_fourDoubleZerosPoly]
  simp only [map_add, map_sub, MvPolynomial.pderiv_C, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_apply, Fin.isValue,
    zero_ne_one, ↓reduceIte]
  simp only [map_ofNat]
  ring

/-- At each of the four zeros `(±1, ±1)`, the evaluated Hessian matrix of `fourDoubleZerosPoly`
equals `256 • 1`. -/
theorem hessian_eval_fourDoubleZerosPoly {x : Fin 2 → ℝ}
    (hx : (x 0 = 1 ∨ x 0 = -1) ∧ (x 1 = 1 ∨ x 1 = -1)) :
    (Matrix.of fun i j : Fin 2 ↦
      MvPolynomial.eval x (Optimization.SumOfSquares.hessianMatrix fourDoubleZerosPoly i j)) =
      (256 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  simp only [Matrix.of_apply, Optimization.SumOfSquares.hessianMatrix_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j
  · change MvPolynomial.eval x (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 fourDoubleZerosPoly)) =
      256 * if (0 : Fin 2) = 0 then 1 else 0
    rw [pderiv_zero_zero_fourDoubleZerosPoly]
    rcases hx with ⟨h0 | h0, h1 | h1⟩ <;> simp [h0, h1] <;> norm_num
  · change MvPolynomial.eval x (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 fourDoubleZerosPoly)) =
      256 * if (0 : Fin 2) = 1 then 1 else 0
    rw [pderiv_zero_one_fourDoubleZerosPoly]
    rcases hx with ⟨h0 | h0, h1 | h1⟩ <;> simp [h0, h1] <;> norm_num
  · change MvPolynomial.eval x (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 fourDoubleZerosPoly)) =
      256 * if (1 : Fin 2) = 0 then 1 else 0
    rw [MvPolynomial.pderiv_comm, pderiv_zero_one_fourDoubleZerosPoly]
    rcases hx with ⟨h0 | h0, h1 | h1⟩ <;> simp [h0, h1] <;> norm_num
  · change MvPolynomial.eval x (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 fourDoubleZerosPoly)) =
      256 * if (1 : Fin 2) = 1 then 1 else 0
    rw [pderiv_one_one_fourDoubleZerosPoly]
    rcases hx with ⟨h0 | h0, h1 | h1⟩ <;> simp [h0, h1] <;> norm_num

/-- At each of the four zeros `(±1, ±1)`, the evaluated Hessian matrix of `fourDoubleZerosPoly` is
strictly positive definite, confirming non-degenerate double-zero multiplicity. -/
theorem posDef_hessian_fourDoubleZerosPoly {x : Fin 2 → ℝ}
    (hx : (x 0 = 1 ∨ x 0 = -1) ∧ (x 1 = 1 ∨ x 1 = -1)) :
    (Matrix.of fun i j : Fin 2 ↦
      MvPolynomial.eval x
        (Optimization.SumOfSquares.hessianMatrix fourDoubleZerosPoly i j)).PosDef := by
  rw [hessian_eval_fourDoubleZerosPoly hx]
  have hH : ((256 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
  have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    fin_cases i <;> simp [h.1, h.2]
  have hquad : star v ⬝ᵥ (((256 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v) =
      256 * (v 0 * v 0 + v 1 * v 1) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.one_apply]
    ring
  rw [hquad]
  rcases hv_ne with h0 | h1
  · have hpos : 0 < v 0 * v 0 := mul_self_pos.mpr h0
    have hnn : 0 ≤ v 1 * v 1 := mul_self_nonneg (v 1)
    linarith
  · have hnn : 0 ≤ v 0 * v 0 := mul_self_nonneg (v 0)
    have hpos : 0 < v 1 * v 1 := mul_self_pos.mpr h1
    linarith

/-- Enumeration of the four double-zero global minimizers `(±1, ±1)` of `fourDoubleZerosPoly`. -/
def fourDoubleZeroPoint : Fin 4 → (Fin 2 → ℝ)
  | 0 => ![1, 1]
  | 1 => ![1, -1]
  | 2 => ![-1, 1]
  | 3 => ![-1, -1]

/-- Definitional formula for `fourDoubleZeroPoint`. -/
theorem fourDoubleZeroPoint_def (k : Fin 4) :
    fourDoubleZeroPoint k =
      match k with
      | 0 => ![1, 1]
      | 1 => ![1, -1]
      | 2 => ![-1, 1]
      | 3 => ![-1, -1] := rfl

/-- The four double-zero points `fourDoubleZeroPoint k` are pairwise distinct. -/
theorem fourDoubleZeroPoint_injective : Function.Injective fourDoubleZeroPoint := by
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | (exfalso
       have h0 := congrFun hab 0
       have h1 := congrFun hab 1
       simp [fourDoubleZeroPoint] at h0 h1
       linarith)

/-- Every `fourDoubleZeroPoint k` evaluates `fourDoubleZerosPoly` to `0`. -/
@[grind =] theorem eval_fourDoubleZerosPoly_fourDoubleZeroPoint (k : Fin 4) :
    MvPolynomial.eval (fourDoubleZeroPoint k) fourDoubleZerosPoly = 0 := by
  fin_cases k <;> simp [fourDoubleZeroPoint]

/-- A point `x : Fin 2 → ℝ` is a zero of `fourDoubleZerosPoly` if and only if it belongs to
`Set.range fourDoubleZeroPoint`. -/
theorem eval_fourDoubleZerosPoly_eq_zero_iff_mem_range (x : Fin 2 → ℝ) :
    MvPolynomial.eval x fourDoubleZerosPoly = 0 ↔ x ∈ Set.range fourDoubleZeroPoint := by
  rw [eval_fourDoubleZerosPoly_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨h0 | h0, h1 | h1⟩
    · refine ⟨0, ?_⟩; ext i; fin_cases i <;> simp [fourDoubleZeroPoint, h0, h1]
    · refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp [fourDoubleZeroPoint, h0, h1]
    · refine ⟨2, ?_⟩; ext i; fin_cases i <;> simp [fourDoubleZeroPoint, h0, h1]
    · refine ⟨3, ?_⟩; ext i; fin_cases i <;> simp [fourDoubleZeroPoint, h0, h1]
  · rintro ⟨k, rfl⟩
    rw [← eval_fourDoubleZerosPoly_eq_zero_iff]
    exact eval_fourDoubleZerosPoly_fourDoubleZeroPoint k

/-- Optimal value `0` for the half-degree-`4` bounded-degree SOS POP on `fourDoubleZerosPoly`. -/
theorem popBoundedSOSOptVal_fourDoubleZerosPoly :
    popBoundedSOSOptVal 4 fourDoubleZerosPoly = 0 := by
  have h0_mem : (0 : ℝ) ∈ popBoundedSOSFeasible 4 fourDoubleZerosPoly := by
    rw [mem_popBoundedSOSFeasible_iff, map_zero, sub_zero]
    exact isBoundedDegreeSOS_fourDoubleZerosPoly
  have hge : (0 : EReal) ≤ popBoundedSOSOptVal 4 fourDoubleZerosPoly := by
    rw [popBoundedSOSOptVal_def]
    exact le_sSup ⟨0, h0_mem, rfl⟩
  have hle : popBoundedSOSOptVal 4 fourDoubleZerosPoly ≤ 0 := by
    calc popBoundedSOSOptVal 4 fourDoubleZerosPoly
        ≤ popMeasureOptVal Set.univ fourDoubleZerosPoly :=
          popBoundedSOSOptVal_le_popMeasureOptVal 4 Set.univ fourDoubleZerosPoly
      _ ≤ (measurePairing (fun z ↦ MvPolynomial.eval z fourDoubleZerosPoly)
            (MeasureTheory.Measure.dirac (fourDoubleZeroPoint 0)) : EReal) :=
          sInf_le ⟨_, dirac_mem_popMeasureFeasible fourDoubleZerosPoly (Set.mem_univ _), rfl⟩
      _ = 0 := by
          rw [measurePairing_eval_dirac, eval_fourDoubleZerosPoly_fourDoubleZeroPoint,
            EReal.coe_zero]
  exact le_antisymm hle hge

/-- Optimal value `0` for the global degree-free SOS POP on `fourDoubleZerosPoly`. -/
theorem popSOSOptVal_fourDoubleZerosPoly :
    popSOSOptVal fourDoubleZerosPoly = 0 := by
  rw [← popBoundedSOSOptVal_eq_popSOSOptVal_of_totalDegree_le (d := 4)
    (by rw [totalDegree_fourDoubleZerosPoly])]
  exact popBoundedSOSOptVal_fourDoubleZerosPoly

/-- Optimal value `0` for the dual measure program on `Set.univ` for `fourDoubleZerosPoly`. -/
theorem popMeasureOptVal_fourDoubleZerosPoly :
    popMeasureOptVal Set.univ fourDoubleZerosPoly = 0 := by
  have hge : (0 : EReal) ≤ popMeasureOptVal Set.univ fourDoubleZerosPoly := by
    rw [← popBoundedSOSOptVal_fourDoubleZerosPoly]
    exact popBoundedSOSOptVal_le_popMeasureOptVal 4 Set.univ fourDoubleZerosPoly
  have hle : popMeasureOptVal Set.univ fourDoubleZerosPoly ≤ 0 := by
    calc popMeasureOptVal Set.univ fourDoubleZerosPoly
        ≤ (measurePairing (fun z ↦ MvPolynomial.eval z fourDoubleZerosPoly)
            (MeasureTheory.Measure.dirac (fourDoubleZeroPoint 0)) : EReal) :=
          sInf_le ⟨_, dirac_mem_popMeasureFeasible fourDoubleZerosPoly (Set.mem_univ _), rfl⟩
      _ = 0 := by
          rw [measurePairing_eval_dirac, eval_fourDoubleZerosPoly_fourDoubleZeroPoint,
            EReal.coe_zero]
  exact le_antisymm hle hge

/-- Convex combination of the four Dirac measures at `fourDoubleZeroPoint k = (±1, ±1)` with
weights `w : Fin 4 → ℝ`. -/
noncomputable def fourDoubleZeroMixture (w : Fin 4 → ℝ) : MeasureTheory.Measure (Fin 2 → ℝ) :=
  ∑ k : Fin 4, ENNReal.ofReal (w k) • MeasureTheory.Measure.dirac (fourDoubleZeroPoint k)

/-- Definitional formula for `fourDoubleZeroMixture`. -/
theorem fourDoubleZeroMixture_def (w : Fin 4 → ℝ) :
    fourDoubleZeroMixture w =
      ∑ k : Fin 4,
        ENNReal.ofReal (w k) • MeasureTheory.Measure.dirac (fourDoubleZeroPoint k) := rfl

private lemma integrable_finset_sum_measure {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (ν : ι → MeasureTheory.Measure α) {f : α → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable f (ν i)) :
    MeasureTheory.Integrable f (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For any probability weight vector `w : Fin 4 → ℝ` (`0 ≤ w k` and `∑ k, w k = 1`), the four-atom
mixture `fourDoubleZeroMixture w` is dual-feasible for `fourDoubleZerosPoly`. -/
theorem fourDoubleZeroMixture_mem_popMeasureFeasible {w : Fin 4 → ℝ}
    (hw_nonneg : ∀ k : Fin 4, 0 ≤ w k) (hw_sum : ∑ k : Fin 4, w k = 1) :
    fourDoubleZeroMixture w ∈ popMeasureFeasible Set.univ fourDoubleZerosPoly := by
  rw [mem_popMeasureFeasible_iff_isProbabilityMeasure]
  have hmass : fourDoubleZeroMixture w Set.univ = 1 := by
    rw [fourDoubleZeroMixture_def]
    simp only [sum_apply, smul_apply,
      MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hw_nonneg k), hw_sum, ENNReal.ofReal_one]
  refine ⟨⟨hmass⟩, by simp, ?_⟩
  rw [fourDoubleZeroMixture_def]
  refine integrable_finset_sum_measure Finset.univ _ fun k _ ↦ ?_
  refine (MeasureTheory.integrable_dirac
    (f := fun x ↦ MvPolynomial.eval x fourDoubleZerosPoly) ?_).smul_measure ENNReal.ofReal_ne_top
  rw [eval_fourDoubleZerosPoly_fourDoubleZeroPoint]
  simp

/-- Every convex combination `fourDoubleZeroMixture w` (`0 ≤ w k`, `∑ k, w k = 1`) of the four
Dirac measures at `(±1, ±1)` attains the dual optimal value `0` on `fourDoubleZerosPoly`. -/
theorem measurePairing_fourDoubleZeroMixture {w : Fin 4 → ℝ}
    (hw_nonneg : ∀ k : Fin 4, 0 ≤ w k) (hw_sum : ∑ k : Fin 4, w k = 1) :
    measurePairing (fun x ↦ MvPolynomial.eval x fourDoubleZerosPoly)
      (fourDoubleZeroMixture w) = 0 := by
  have hμ := fourDoubleZeroMixture_mem_popMeasureFeasible hw_nonneg hw_sum
  have hmin : ∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)),
      MvPolynomial.eval (fourDoubleZeroPoint 0) fourDoubleZerosPoly ≤
        MvPolynomial.eval x fourDoubleZerosPoly := fun x _ ↦ by
    rw [eval_fourDoubleZerosPoly_fourDoubleZeroPoint]
    exact isBoundedDegreeSOS_fourDoubleZerosPoly.eval_nonneg x
  have hiff := measurePairing_eq_min_iff_ae_eq hmin hμ
  rw [eval_fourDoubleZerosPoly_fourDoubleZeroPoint] at hiff
  refine hiff.mpr ?_
  change (fourDoubleZeroMixture w)
      {x : Fin 2 → ℝ | ¬ MvPolynomial.eval x fourDoubleZerosPoly = 0} = 0
  rw [fourDoubleZeroMixture_def]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk : fourDoubleZeroPoint k ∉
      {x : Fin 2 → ℝ | ¬ MvPolynomial.eval x fourDoubleZerosPoly = 0} := by
    simp only [Set.mem_ofPred_eq, not_not]
    exact eval_fourDoubleZerosPoly_fourDoubleZeroPoint k
  rw [MeasureTheory.Measure.dirac_apply, Set.indicator_of_notMem hk, mul_zero]

/-- Any dual-feasible probability measure `μ ∈ popMeasureFeasible Set.univ fourDoubleZerosPoly`
attains the optimal value `0` if and only if `μ` is concentrated almost everywhere on the four
minimizers `Set.range fourDoubleZeroPoint`. -/
theorem measurePairing_fourDoubleZerosPoly_eq_zero_iff_ae_mem_range
    {μ : MeasureTheory.Measure (Fin 2 → ℝ)}
    (hμ : μ ∈ popMeasureFeasible Set.univ fourDoubleZerosPoly) :
    measurePairing (fun x ↦ MvPolynomial.eval x fourDoubleZerosPoly) μ = 0 ↔
      ∀ᵐ x ∂μ, x ∈ Set.range fourDoubleZeroPoint := by
  have hmin : ∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)),
      MvPolynomial.eval (fourDoubleZeroPoint 0) fourDoubleZerosPoly ≤
        MvPolynomial.eval x fourDoubleZerosPoly := fun x _ ↦ by
    rw [eval_fourDoubleZerosPoly_fourDoubleZeroPoint]
    exact isBoundedDegreeSOS_fourDoubleZerosPoly.eval_nonneg x
  have hiff := measurePairing_eq_min_iff_ae_eq hmin hμ
  rw [eval_fourDoubleZerosPoly_fourDoubleZeroPoint] at hiff
  rw [hiff]
  exact Filter.eventually_congr
    (Filter.Eventually.of_forall fun x ↦ eval_fourDoubleZerosPoly_eq_zero_iff_mem_range x)

end FourDoubleZerosBenchmark

end Papers.arxiv_2509_12859
