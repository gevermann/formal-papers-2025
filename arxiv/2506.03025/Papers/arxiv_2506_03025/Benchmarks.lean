module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovico Bruni Bruno, Francesco Dell'Accio,
   Wolfgang Erb, Federico Nudo, "Bivariate polynomial histopolation techniques on Padua, Fekete
   and Leja triangles", arXiv:2506.03025, https://arxiv.org/abs/2506.03025v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2506_03025.FeketeTriangles
public import Papers.arxiv_2506_03025.PaduaHistopolation

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Total-Degree-Graded Bases, Benchmark Functions, and Friedrichs–Keller Non-Vacuity

Formalization of total-degree-graded bivariate Chebyshev and monomial bases of `ℙ_d(ℝ²)` with
exact unit uniform norm on `[-1, 1]²`, the three benchmark test functions of Section 4, and a
joint intended-domain non-vacuity theorem on an explicit Friedrichs–Keller triangulation from
Ludovico Bruni Bruno, Francesco Dell'Accio, Wolfgang Erb, and Federico Nudo, *Bivariate
polynomial histopolation techniques on Padua, Fekete and Leja triangles* (`arXiv:2506.03025v1`).

## Main declarations

* `bivCantorRank`, `gradedBivIdx`, `gradedBivIdx_castLE_val`, `sum_gradedBivIdx_mono`:
  Cantor triangular rank `(α₀ + α₁)(α₀ + α₁ + 1) / 2 + α₀` and total-degree-graded enumeration
  `Fin (paduaDim d) ≃ {α : Fin 2 → ℕ // ∑ i, α i ≤ d}` with degree-independent prefixes.
* `cheb2DBasis`, `monomial2DBasis`, `cheb2DBasis_castLE_coe`, `monomial2DBasis_castLE_coe`,
  `span_cheb2DBasis_castLE`, `span_monomial2DBasis_castLE`, `supNormOn_cheb2DBasis`,
  `supNormOn_monomial2DBasis`: total-degree-graded bivariate Chebyshev and monomial bases of
  `ℙ_d(ℝ²)`, prefix span compatibility (`m ≤ d`), and exact uniform norm `1` on `[-1, 1]²`.
* `testFun1`, `testFun1Map`, `contDiff_testFun1`, `norm_testFun1Map_bounds`,
  `testFun2`, `testFun2Map`, `continuous_testFun2`, `supNormOn_testFun2`, `norm_testFun2Map`,
  `not_differentiableAt_testFun2_antidiag`,
  `testFun3`, `testFun3Map`, `contDiff_testFun3`, `supNormOn_testFun3`, `norm_testFun3Map`:
  benchmark test functions on `ℝ²` and `C([-1, 1]², ℝ)`, smoothness vs. anti-diagonal
  non-differentiability, and uniform norms.
* `paduaTrianglesIndexFin`, `friedrichsKeller_10M_arccos_cond_two`,
  `joint_padua_friedrichsKeller_nonvacuity`: simultaneous concrete realization of Proposition
  `\ref{thmimp}`, Corollary `\ref{conditionOnm}`, Propositions `\ref{prop:stability}`,
  `\ref{Thm:EstimateOfNorm}`, `\ref{prop:intnorm}`, `\ref{prop:stability2}`, and discrete Fekete
  existence on `friedrichsKellerTriangulation`.
* `literalBoundCounterTri`, `literalBoundCounterDomain`, `literalBoundCounterTriangulation`,
  `histopolationRegressionCLM_norm_gt_literal_D`: explicit 7-triangle counterexample to the literal
  `D`-formula `‖Π̂_d‖_op ≤ ζ_d(D) + η_d(D)` (`Proposition \ref{Thm:EstimateOfNorm}`,
  `\eqref{eq:BoundThm}`, and Section 3.3 `paper.tex:921`) at `d = 1`, `M = 1`, `D = 3`, `N = 7`
  showing `‖Π̂_1‖_op ≥ 9067 / 1687 > 8287 / 1687 = ζ_1(D) + η_1(D)` for every orthogonal QR
  factorization `(Q, R_1, R_2)` of `C`, both on `paduaSquare = [-1, 1]²` and on the triangulated
  compact polygonal domain `literalBoundCounterDomain`.

## Source correspondence

* `paper.tex` (`arXiv:2506.03025v1`):
  * Section 2.2 (`paper.tex:380`), Proposition `\ref{Thm:EstimateOfNorm}` (`paper.tex:570`),
    Remark 2.4 (`paper.tex:686`), Algorithm `\ref{algfinal}`(b) (`paper.tex:1032`):
    `gradedBivIdx`, `cheb2DBasis`, `monomial2DBasis`, `supNormOn_cheb2DBasis`,
    `supNormOn_monomial2DBasis`.
  * Section 4 (`paper.tex:1095-1100`): `testFun1`, `testFun2`, `testFun3`, `testFun1Map`,
    `testFun2Map`, `testFun3Map`, `not_differentiableAt_testFun2_antidiag`, `norm_testFun2Map`,
    `norm_testFun3Map`.

## Formalization Notes

* In Proposition `\ref{Thm:EstimateOfNorm}` (`\eqref{eq:BoundThm}`, `paper.tex:573-577`),
  replacing `N` by `D` in `η_d` (`paper.tex:632`) fails when `N > D + M`: at `d = 1`, `M = 1`,
  `D = 3`, `N = 7` with `B = cheb2DBasis 1`, `histopolationRegressionCLM_norm_gt_literal_D`
  establishes `‖Π̂_1‖_op ≥ 9067 / 1687 > 8287 / 1687 = ζ_1(D) + η_1(D)`.
-/

public section

namespace Papers.arxiv_2506_03025

open MeasureTheory Set
open scoped BigOperators Matrix

/-! ### 1. Total-Degree-Graded Bivariate Chebyshev and Monomial Bases -/

private lemma two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma two_mul_tri_div (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (two_dvd_mul_succ n)

/-- Cantor triangular rank `(α 0 + α 1) * (α 0 + α 1 + 1) / 2 + α 0` ordering bivariate
exponent pairs `(α 0, α 1)` primarily by total degree `α 0 + α 1` and secondarily by `α 0`. -/
def bivCantorRank (α : Fin 2 → ℕ) : ℕ :=
  (α 0 + α 1) * (α 0 + α 1 + 1) / 2 + α 0

/-- Unapplied definitional equation for `bivCantorRank`. -/
theorem bivCantorRank_def :
    bivCantorRank = fun α : Fin 2 → ℕ ↦ (α 0 + α 1) * (α 0 + α 1 + 1) / 2 + α 0 := by
  rfl

/-- Applied formula for `bivCantorRank α`. -/
@[simp, grind =]
theorem bivCantorRank_apply (α : Fin 2 → ℕ) :
    bivCantorRank α = (α 0 + α 1) * (α 0 + α 1 + 1) / 2 + α 0 := by
  rfl

private lemma two_mul_bivCantorRank (α : Fin 2 → ℕ) :
    2 * bivCantorRank α = (α 0 + α 1) * (α 0 + α 1 + 1) + 2 * α 0 := by
  rw [bivCantorRank_apply, Nat.mul_add, two_mul_tri_div]

private lemma bivCantorRank_lt_of_sum_lt {α β : Fin 2 → ℕ}
    (hlt : α 0 + α 1 < β 0 + β 1) : bivCantorRank α < bivCantorRank β := by
  have h1 := two_mul_bivCantorRank α
  have h2 := two_mul_bivCantorRank β
  have hs : α 0 + α 1 + 1 ≤ β 0 + β 1 := hlt
  have hmul : (α 0 + α 1 + 1) * (α 0 + α 1 + 2) ≤ (β 0 + β 1) * (β 0 + β 1 + 1) :=
    Nat.mul_le_mul hs (Nat.add_le_add_right hs 1)
  have hstrict : 2 * bivCantorRank α < 2 * bivCantorRank β := by nlinarith
  omega

/-- The Cantor triangular rank is strictly bounded by `paduaDim d` whenever `∑ i, α i ≤ d`. -/
theorem bivCantorRank_lt_paduaDim {d : ℕ} {α : Fin 2 → ℕ} (hα : ∑ i : Fin 2, α i ≤ d) :
    bivCantorRank α < paduaDim d := by
  have hsum : α 0 + α 1 ≤ d := by simpa [Fin.sum_univ_two] using hα
  have h1 := two_mul_bivCantorRank α
  have h2 : 2 * paduaDim d = (d + 1) * (d + 2) := by
    rw [paduaDim_def, show d + 2 = (d + 1) + 1 from rfl, two_mul_tri_div]
  have hmul : (α 0 + α 1 + 1) * (α 0 + α 1 + 2) ≤ (d + 1) * (d + 2) :=
    Nat.mul_le_mul (Nat.add_le_add_right hsum 1) (Nat.add_le_add_right hsum 2)
  have hstrict : 2 * bivCantorRank α < 2 * paduaDim d := by nlinarith
  omega

/-- Global injectivity of `bivCantorRank` on bivariate multi-indices `Fin 2 → ℕ`. -/
theorem bivCantorRank_injective : Function.Injective bivCantorRank := by
  intro α β heq
  have hsum_eq : α 0 + α 1 = β 0 + β 1 := by
    rcases lt_trichotomy (α 0 + α 1) (β 0 + β 1) with hlt | h | hgt
    · exact absurd heq (bivCantorRank_lt_of_sum_lt hlt).ne
    · exact h
    · exact absurd heq.symm (bivCantorRank_lt_of_sum_lt hgt).ne
  have h0 : α 0 = β 0 := by
    have ha := bivCantorRank_apply α
    have hb := bivCantorRank_apply β
    rw [hsum_eq] at ha
    omega
  have h1 : α 1 = β 1 := by omega
  ext i
  fin_cases i
  · exact h0
  · exact h1

private def gradedBivRank (d : ℕ) (α : {α : Fin 2 → ℕ // ∑ i : Fin 2, α i ≤ d}) :
    Fin (paduaDim d) :=
  ⟨bivCantorRank α.1, bivCantorRank_lt_paduaDim α.2⟩

private def paduaIndexEquivBoundedBiv (d : ℕ) :
    PaduaIndex d ≃ {α : Fin 2 → ℕ // ∑ i : Fin 2, α i ≤ d} where
  toFun p := ⟨![p.1.1, p.1.2], by simpa [Fin.sum_univ_two] using p.2⟩
  invFun α := ⟨(α.1 0, α.1 1), by simpa [Fin.sum_univ_two] using α.2⟩
  left_inv _ := Subtype.ext (Prod.ext rfl rfl)
  right_inv _ := Subtype.ext (by ext i; fin_cases i <;> rfl)

private lemma gradedBivRank_bijective (d : ℕ) : Function.Bijective (gradedBivRank d) := by
  have hinj : Function.Injective (gradedBivRank d) := fun α β h ↦
    Subtype.ext (bivCantorRank_injective (congrArg Fin.val h))
  let e := paduaIndexEquivBoundedBiv d
  have hcomp_bij : Function.Bijective ((gradedBivRank d) ∘ e) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj.comp e.injective, by rw [card_paduaIndex d, Fintype.card_fin]⟩
  exact (Function.Bijective.of_comp_iff (gradedBivRank d) e.bijective).mp hcomp_bij

/-- Total-degree-graded bijection `Fin (paduaDim d) ≃ {α : Fin 2 → ℕ // ∑ i, α i ≤ d}` inverse
to the Cantor triangular rank `(α 0 + α 1) * (α 0 + α 1 + 1) / 2 + α 0`. -/
noncomputable def gradedBivIdx (d : ℕ) :
    Fin (paduaDim d) ≃ {α : Fin 2 → ℕ // ∑ i : Fin 2, α i ≤ d} :=
  (Equiv.ofBijective (gradedBivRank d) (gradedBivRank_bijective d)).symm

/-- Applying `bivCantorRank` to `gradedBivIdx d k` recovers the underlying natural index `k.1`. -/
theorem bivCantorRank_gradedBivIdx (d : ℕ) (k : Fin (paduaDim d)) :
    bivCantorRank (gradedBivIdx d k).1 = k.1 := by
  change (Equiv.ofBijective (gradedBivRank d) (gradedBivRank_bijective d)
    (gradedBivIdx d k)).1 = k.1
  exact congrArg Fin.val
    ((Equiv.ofBijective (gradedBivRank d) (gradedBivRank_bijective d)).apply_symm_apply k)

/-- The inverse `(gradedBivIdx d).symm` evaluates on `α` to `bivCantorRank α.1`. -/
@[simp]
theorem gradedBivIdx_symm_val (d : ℕ) (α : {α : Fin 2 → ℕ // ∑ i : Fin 2, α i ≤ d}) :
    ((gradedBivIdx d).symm α : ℕ) = bivCantorRank α.1 := by
  rfl

/-- Total-degree monotonicity of `gradedBivIdx d`: larger indices have nondecreasing total
degree `∑ i, α i`. -/
theorem sum_gradedBivIdx_mono {d : ℕ} {i j : Fin (paduaDim d)} (hij : i ≤ j) :
    ∑ c : Fin 2, (gradedBivIdx d i).1 c ≤ ∑ c : Fin 2, (gradedBivIdx d j).1 c := by
  simp only [Fin.sum_univ_two]
  by_contra hlt
  push Not at hlt
  have hrank := bivCantorRank_lt_of_sum_lt hlt
  rw [bivCantorRank_gradedBivIdx, bivCantorRank_gradedBivIdx] at hrank
  exact absurd hij (not_le.mpr hrank)

/-- Degree-independent prefix property of `gradedBivIdx`: for `m ≤ d`, the first `paduaDim m`
multi-indices of `gradedBivIdx d` coincide identically with `gradedBivIdx m`. -/
@[simp]
theorem gradedBivIdx_castLE_val {m d : ℕ} (hmd : m ≤ d) (k : Fin (paduaDim m)) :
    (gradedBivIdx d (Fin.castLE (paduaDim_mono hmd) k)).1 = (gradedBivIdx m k).1 := by
  apply bivCantorRank_injective
  rw [bivCantorRank_gradedBivIdx, bivCantorRank_gradedBivIdx, Fin.val_castLE]

/-- Total-degree-graded bivariate Chebyshev basis of `ℙ_d(ℝ²)` indexed by `Fin (paduaDim d)`. -/
noncomputable def cheb2DBasis (d : ℕ) :
    Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d) :=
  (Polynomial.Chebyshev.mvChebyshevBasisRestrictTotalDegree ℝ d).reindex (gradedBivIdx d).symm

/-- Definitional reindexing formula for `cheb2DBasis d`. -/
theorem cheb2DBasis_def (d : ℕ) :
    cheb2DBasis d =
      (Polynomial.Chebyshev.mvChebyshevBasisRestrictTotalDegree ℝ d).reindex
        (gradedBivIdx d).symm := by
  rfl

/-- Coercion of `cheb2DBasis d k` to `MvPolynomial (Fin 2) ℝ` equals the bivariate Chebyshev
polynomial indexed by `(gradedBivIdx d k).1`. -/
@[simp]
theorem coe_cheb2DBasis_apply (d : ℕ) (k : Fin (paduaDim d)) :
    ((cheb2DBasis d k : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d) :
      MvPolynomial (Fin 2) ℝ) = Polynomial.Chebyshev.mvChebyshev ℝ (gradedBivIdx d k).1 := by
  rw [cheb2DBasis_def, Module.Basis.reindex_apply, Equiv.symm_symm,
    Polynomial.Chebyshev.coe_mvChebyshevBasisRestrictTotalDegree_apply]

/-- Evaluation of `Polynomial.Chebyshev.mvChebyshev ℝ α` at `x : Vec2` as a product of univariate
Chebyshev polynomials of the first kind. -/
@[simp]
theorem evalVec2_mvChebyshev (α : Fin 2 → ℕ) (x : Vec2) :
    evalVec2 (Polynomial.Chebyshev.mvChebyshev ℝ α) x =
      (Polynomial.Chebyshev.T ℝ (α 0)).eval (x 0) *
        (Polynomial.Chebyshev.T ℝ (α 1)).eval (x 1) := by
  rw [evalVec2_def, Polynomial.Chebyshev.eval_mvChebyshev, Fin.prod_univ_two]

/-- Pointwise evaluation formula for `cheb2DBasis d k` on `Vec2`. -/
theorem evalVec2_cheb2DBasis (d : ℕ) (k : Fin (paduaDim d)) (x : Vec2) :
    evalVec2 (cheb2DBasis d k).1 x =
      (Polynomial.Chebyshev.T ℝ ((gradedBivIdx d k).1 0)).eval (x 0) *
        (Polynomial.Chebyshev.T ℝ ((gradedBivIdx d k).1 1)).eval (x 1) := by
  rw [coe_cheb2DBasis_apply, evalVec2_mvChebyshev]

private lemma monomial_gradedBivIdx_mem (d : ℕ) (k : Fin (paduaDim d)) :
    (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (gradedBivIdx d k).1) (1 : ℝ) :
      MvPolynomial (Fin 2) ℝ) ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d := by
  rw [MvPolynomial.mem_restrictTotalDegree]
  refine (MvPolynomial.totalDegree_monomial_le _ (1 : ℝ)).trans ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  exact (gradedBivIdx d k).2

private lemma linearIndependent_monomial_gradedBivIdx (d : ℕ) :
    LinearIndependent ℝ (fun k : Fin (paduaDim d) ↦
      (⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (gradedBivIdx d k).1) (1 : ℝ),
        monomial_gradedBivIdx_mem d k⟩ : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k₀
  let s : Fin (paduaDim d) → (Fin 2 →₀ ℕ) :=
    fun k ↦ Finsupp.equivFunOnFinite.symm (gradedBivIdx d k).1
  have hs_inj : Function.Injective s := fun i j hij ↦
    (gradedBivIdx d).injective (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective hij))
  have hval : (∑ k : Fin (paduaDim d), c k • MvPolynomial.monomial (s k) (1 : ℝ)) = 0 := by
    simpa only [s, Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero] using
      congrArg Subtype.val hc
  have hcoeff := congrArg (MvPolynomial.lcoeff ℝ (s k₀)) hval
  rw [map_zero, map_sum] at hcoeff
  have hsum_eq : (∑ x : Fin (paduaDim d),
      MvPolynomial.lcoeff ℝ (s k₀) (c x • MvPolynomial.monomial (s x) (1 : ℝ))) = c k₀ := by
    calc
      ∑ x : Fin (paduaDim d),
          MvPolynomial.lcoeff ℝ (s k₀) (c x • MvPolynomial.monomial (s x) (1 : ℝ))
          = ∑ x : Fin (paduaDim d), if x = k₀ then c x else 0 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [map_smul, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, smul_eq_mul]
            by_cases hx : x = k₀
            · subst hx; simp
            · rw [ite_eq_right_iff.mpr fun h ↦ (hx (hs_inj h)).elim,
                ite_eq_right_iff.mpr fun h ↦ (hx h).elim, mul_zero]
      _ = c k₀ := by simp
  rwa [hsum_eq] at hcoeff

/-- Total-degree-graded bivariate monomial basis `{x₀^{α₀} x₁^{α₁}}` of `ℙ_d(ℝ²)` indexed by
`Fin (paduaDim d)` in the Cantor triangular order `gradedBivIdx d`. -/
noncomputable def monomial2DBasis (d : ℕ) :
    Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d) :=
  have : Nonempty (Fin (paduaDim d)) := ⟨⟨0, paduaDim_pos d⟩⟩
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_monomial_gradedBivIdx d)
    (by rw [Fintype.card_fin, finrank_restrictTotalDegree_eq_paduaDim])

/-- Coercion of `monomial2DBasis d k` to `MvPolynomial (Fin 2) ℝ` equals the monic monomial with
exponent `(gradedBivIdx d k).1`. -/
@[simp]
theorem coe_monomial2DBasis_apply (d : ℕ) (k : Fin (paduaDim d)) :
    ((monomial2DBasis d k : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d) :
      MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (gradedBivIdx d k).1) (1 : ℝ) := by
  simp [monomial2DBasis]

/-- Pointwise evaluation formula `x₀^{α₀} x₁^{α₁}` for `monomial2DBasis d k` on `Vec2`. -/
theorem evalVec2_monomial2DBasis (d : ℕ) (k : Fin (paduaDim d)) (x : Vec2) :
    evalVec2 (monomial2DBasis d k).1 x =
      x 0 ^ (gradedBivIdx d k).1 0 * x 1 ^ (gradedBivIdx d k).1 1 := by
  rw [coe_monomial2DBasis_apply, evalVec2_def, MvPolynomial.eval_monomial, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  rfl

private lemma span_range_coe_basis {m : ℕ}
    (B : Module.Basis (Fin (paduaDim m)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m)) :
    Submodule.span ℝ (Set.range fun k : Fin (paduaDim m) ↦ (B k).1) =
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ m := by
  let S := MvPolynomial.restrictTotalDegree (Fin 2) ℝ m
  have hrng : (Set.range fun k : Fin (paduaDim m) ↦ (B k).1) = S.subtype '' Set.range B := by
    ext p; simp
  rw [hrng, ← Submodule.map_span, B.span_eq, Submodule.map_subtype_top]

/-- Prefix-degree equality for `cheb2DBasis`: when `m ≤ d`, the first `paduaDim m` elements of
`cheb2DBasis d` coincide as polynomials with `cheb2DBasis m`. -/
theorem cheb2DBasis_castLE_coe {m d : ℕ} (hmd : m ≤ d) (k : Fin (paduaDim m)) :
    (cheb2DBasis d (Fin.castLE (paduaDim_mono hmd) k)).1 = (cheb2DBasis m k).1 := by
  rw [coe_cheb2DBasis_apply, coe_cheb2DBasis_apply, gradedBivIdx_castLE_val hmd]

/-- For `m ≤ d`, the first `paduaDim m` elements of `cheb2DBasis d` lie in `ℙ_m(ℝ²)`. -/
theorem cheb2DBasis_castLE_mem {m d : ℕ} (hmd : m ≤ d) (k : Fin (paduaDim m)) :
    (cheb2DBasis d (Fin.castLE (paduaDim_mono hmd) k)).1 ∈
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ m := by
  rw [cheb2DBasis_castLE_coe hmd k]
  exact (cheb2DBasis m k).2

/-- For `m ≤ d`, the first `paduaDim m` elements of `cheb2DBasis d` span `ℙ_m(ℝ²)`. -/
theorem span_cheb2DBasis_castLE {m d : ℕ} (hmd : m ≤ d) :
    Submodule.span ℝ
        (Set.range fun k : Fin (paduaDim m) ↦
          (cheb2DBasis d (Fin.castLE (paduaDim_mono hmd) k)).1) =
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ m := by
  simp_rw [cheb2DBasis_castLE_coe hmd]
  exact span_range_coe_basis (cheb2DBasis m)

/-- Prefix-degree equality for `monomial2DBasis`: when `m ≤ d`, the first `paduaDim m` elements
of `monomial2DBasis d` coincide as polynomials with `monomial2DBasis m`. -/
theorem monomial2DBasis_castLE_coe {m d : ℕ} (hmd : m ≤ d) (k : Fin (paduaDim m)) :
    (monomial2DBasis d (Fin.castLE (paduaDim_mono hmd) k)).1 = (monomial2DBasis m k).1 := by
  rw [coe_monomial2DBasis_apply, coe_monomial2DBasis_apply, gradedBivIdx_castLE_val hmd]

/-- For `m ≤ d`, the first `paduaDim m` elements of `monomial2DBasis d` lie in `ℙ_m(ℝ²)`. -/
theorem monomial2DBasis_castLE_mem {m d : ℕ} (hmd : m ≤ d) (k : Fin (paduaDim m)) :
    (monomial2DBasis d (Fin.castLE (paduaDim_mono hmd) k)).1 ∈
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ m := by
  rw [monomial2DBasis_castLE_coe hmd k]
  exact (monomial2DBasis m k).2

/-- For `m ≤ d`, the first `paduaDim m` elements of `monomial2DBasis d` span `ℙ_m(ℝ²)`. -/
theorem span_monomial2DBasis_castLE {m d : ℕ} (hmd : m ≤ d) :
    Submodule.span ℝ
        (Set.range fun k : Fin (paduaDim m) ↦
          (monomial2DBasis d (Fin.castLE (paduaDim_mono hmd) k)).1) =
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ m := by
  simp_rw [monomial2DBasis_castLE_coe hmd]
  exact span_range_coe_basis (monomial2DBasis m)

/-- Every element of `cheb2DBasis d` has exact uniform norm `1` on `paduaSquare = [-1, 1]²`. -/
theorem supNormOn_cheb2DBasis (d : ℕ) (j : Fin (paduaDim d)) :
    supNormOn paduaSquare (evalVec2 (cheb2DBasis d j).1) = 1 := by
  apply le_antisymm
  · refine supNormOn_le paduaSquare_nonempty fun x hx ↦ ?_
    rw [coe_cheb2DBasis_apply, evalVec2_def]
    refine Polynomial.Chebyshev.abs_eval_mvChebyshev_le_one _ fun i ↦ ?_
    rcases mem_paduaSquare_iff.mp hx with ⟨h0, h1⟩
    fin_cases i
    · exact abs_le.mpr h0
    · exact abs_le.mpr h1
  · have h11 : vec2 1 1 ∈ paduaSquare := by
      simp [mem_paduaSquare_iff, Set.mem_Icc]
    have hev : |evalVec2 (cheb2DBasis d j).1 (vec2 1 1)| = 1 := by
      rw [evalVec2_cheb2DBasis, vec2_zero, vec2_one]
      have hT0 : (Polynomial.Chebyshev.T ℝ ((gradedBivIdx d j).1 0)).eval 1 = 1 :=
        Polynomial.Chebyshev.T_eval_one (R := ℝ) _
      have hT1 : (Polynomial.Chebyshev.T ℝ ((gradedBivIdx d j).1 1)).eval 1 = 1 :=
        Polynomial.Chebyshev.T_eval_one (R := ℝ) _
      rw [hT0, hT1, mul_one, abs_one]
    rw [← hev]
    exact abs_le_supNormOn isCompact_paduaSquare
      (continuous_evalVec2 (cheb2DBasis d j).1).continuousOn h11

/-- Uniform norm upper bound `≤ 1` on `[-1, 1]²` for `cheb2DBasis d`. -/
theorem supNormOn_cheb2DBasis_le_one (d : ℕ) (j : Fin (paduaDim d)) :
    supNormOn paduaSquare (evalVec2 (cheb2DBasis d j).1) ≤ 1 :=
  (supNormOn_cheb2DBasis d j).le

/-- Every element of `monomial2DBasis d` has exact uniform norm `1` on `paduaSquare = [-1, 1]²`. -/
theorem supNormOn_monomial2DBasis (d : ℕ) (j : Fin (paduaDim d)) :
    supNormOn paduaSquare (evalVec2 (monomial2DBasis d j).1) = 1 := by
  apply le_antisymm
  · refine supNormOn_le paduaSquare_nonempty fun x hx ↦ ?_
    rcases mem_paduaSquare_iff.mp hx with ⟨h0, h1⟩
    rw [evalVec2_monomial2DBasis, abs_mul, abs_pow, abs_pow]
    have hp0 : |x 0| ^ (gradedBivIdx d j).1 0 ≤ 1 :=
      pow_le_one₀ (abs_nonneg _) (abs_le.mpr h0)
    have hp1 : |x 1| ^ (gradedBivIdx d j).1 1 ≤ 1 :=
      pow_le_one₀ (abs_nonneg _) (abs_le.mpr h1)
    nlinarith [pow_nonneg (abs_nonneg (x 0)) ((gradedBivIdx d j).1 0),
      pow_nonneg (abs_nonneg (x 1)) ((gradedBivIdx d j).1 1)]
  · have h11 : vec2 1 1 ∈ paduaSquare := by
      simp [mem_paduaSquare_iff, Set.mem_Icc]
    have hev : |evalVec2 (monomial2DBasis d j).1 (vec2 1 1)| = 1 := by
      rw [evalVec2_monomial2DBasis, vec2_zero, vec2_one, one_pow, one_pow, mul_one, abs_one]
    rw [← hev]
    exact abs_le_supNormOn isCompact_paduaSquare
      (continuous_evalVec2 (monomial2DBasis d j).1).continuousOn h11

/-- Uniform norm upper bound `≤ 1` on `[-1, 1]²` for `monomial2DBasis d`. -/
theorem supNormOn_monomial2DBasis_le_one (d : ℕ) (j : Fin (paduaDim d)) :
    supNormOn paduaSquare (evalVec2 (monomial2DBasis d j).1) ≤ 1 :=
  (supNormOn_monomial2DBasis d j).le

/-! ### 2. Benchmark Test Functions on `[-1, 1]²` -/

/-- First benchmark test function `f₁(x, y) = exp(x + y) * sin(π x y)` on `Vec2`. -/
noncomputable def testFun1 (x : Vec2) : ℝ :=
  Real.exp (x 0 + x 1) * Real.sin (Real.pi * x 0 * x 1)

/-- Unapplied definitional equation for `testFun1`. -/
theorem testFun1_def :
    testFun1 = fun x : Vec2 ↦ Real.exp (x 0 + x 1) * Real.sin (Real.pi * x 0 * x 1) := by rfl

/-- Pointwise formula for `testFun1 x`. -/
@[simp, grind =] theorem testFun1_apply (x : Vec2) :
    testFun1 x = Real.exp (x 0 + x 1) * Real.sin (Real.pi * x 0 * x 1) := by rfl

/-- Smoothness (`C^∞`) of `testFun1` on `Vec2`. -/
theorem contDiff_testFun1 : ContDiff ℝ (⊤ : ℕ∞) testFun1 := by
  rw [testFun1_def]
  have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec2 ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec2 ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  exact (Real.contDiff_exp.comp (hp0.add hp1)).mul
    (Real.contDiff_sin.comp ((contDiff_const.mul hp0).mul hp1))

/-- Continuity of `testFun1` on `Vec2`. -/
theorem continuous_testFun1 : Continuous testFun1 := contDiff_testFun1.continuous

/-- Continuous restriction of `testFun1` to `paduaSquare = [-1, 1]²`. -/
noncomputable def testFun1Map : C(paduaSquare, ℝ) :=
  ⟨fun x ↦ testFun1 x.1, continuous_testFun1.comp continuous_subtype_val⟩

/-- Evaluation of `testFun1Map` on `paduaSquare`. -/
@[simp, grind =] theorem testFun1Map_apply (x : paduaSquare) : testFun1Map x = testFun1 x.1 := by
  rfl

/-- Explicit two-sided uniform norm enclosure `exp (3 / 2) ≤ ‖testFun1Map‖ ≤ exp 2` on
`[-1, 1]²`. -/
theorem norm_testFun1Map_bounds :
    Real.exp (3 / 2) ≤ ‖testFun1Map‖ ∧ ‖testFun1Map‖ ≤ Real.exp 2 := by
  rw [norm_continuousMap_eq_supNormOn paduaSquare_nonempty testFun1Map testFun1 fun _ ↦ rfl]
  constructor
  · have hmem : vec2 1 (1 / 2) ∈ paduaSquare := by
      rw [mem_paduaSquare_iff, vec2_zero, vec2_one]
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    have hev : |testFun1 (vec2 1 (1 / 2))| = Real.exp (3 / 2) := by
      rw [testFun1_apply, vec2_zero, vec2_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
        show Real.pi * 1 * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one,
        abs_of_pos (Real.exp_pos _)]
    rw [← hev]
    exact abs_le_supNormOn isCompact_paduaSquare continuous_testFun1.continuousOn hmem
  · refine supNormOn_le paduaSquare_nonempty fun x hx ↦ ?_
    rcases mem_paduaSquare_iff.mp hx with ⟨⟨_, h0⟩, ⟨_, h1⟩⟩
    rw [testFun1_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (x 0 + x 1) * |Real.sin (Real.pi * x 0 * x 1)|
          ≤ Real.exp (x 0 + x 1) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le
      _ = Real.exp (x 0 + x 1) := mul_one _
      _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)

/-- Second benchmark test function `f₂(x, y) = |x + y|` on `Vec2`. -/
def testFun2 (x : Vec2) : ℝ := |x 0 + x 1|

/-- Unapplied definitional equation for `testFun2`. -/
theorem testFun2_def : testFun2 = fun x : Vec2 ↦ |x 0 + x 1| := by rfl

/-- Pointwise formula for `testFun2 x`. -/
@[simp, grind =] theorem testFun2_apply (x : Vec2) : testFun2 x = |x 0 + x 1| := by rfl

/-- Continuity of `testFun2` on `Vec2`. -/
theorem continuous_testFun2 : Continuous testFun2 := by
  rw [testFun2_def]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.add
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous).abs

/-- Continuous restriction of `testFun2` to `paduaSquare = [-1, 1]²`. -/
def testFun2Map : C(paduaSquare, ℝ) :=
  ⟨fun x ↦ testFun2 x.1, continuous_testFun2.comp continuous_subtype_val⟩

/-- Evaluation of `testFun2Map` on `paduaSquare`. -/
@[simp, grind =] theorem testFun2Map_apply (x : paduaSquare) : testFun2Map x = testFun2 x.1 := by
  rfl

/-- Exact uniform supremum norm `supNormOn paduaSquare testFun2 = 2`. -/
@[simp] theorem supNormOn_testFun2 : supNormOn paduaSquare testFun2 = 2 := by
  apply le_antisymm
  · refine supNormOn_le paduaSquare_nonempty fun x hx ↦ ?_
    rcases mem_paduaSquare_iff.mp hx with ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩
    rw [testFun2_apply, abs_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  · have h11 : vec2 1 1 ∈ paduaSquare := by simp [mem_paduaSquare_iff, Set.mem_Icc]
    have hev : |testFun2 (vec2 1 1)| = 2 := by rw [testFun2_apply, vec2_zero, vec2_one]; norm_num
    rw [← hev]; exact abs_le_supNormOn isCompact_paduaSquare continuous_testFun2.continuousOn h11

/-- Exact uniform norm `‖testFun2Map‖ = 2` in `C(paduaSquare, ℝ)`. -/
@[simp] theorem norm_testFun2Map : ‖testFun2Map‖ = 2 := by
  rw [norm_continuousMap_eq_supNormOn paduaSquare_nonempty testFun2Map testFun2 fun _ ↦ rfl,
    supNormOn_testFun2]

/-- Non-differentiability of `testFun2` at every point `(t, -t)` along the diagonal `x = -y`. -/
theorem not_differentiableAt_testFun2_antidiag (t : ℝ) :
    ¬ DifferentiableAt ℝ testFun2 (vec2 t (-t)) := by
  intro hd
  let γ : ℝ → Vec2 := fun s ↦ vec2 t (-t) + s • vec2 1 0
  have hγ0 : γ 0 = vec2 t (-t) := by simp [γ]
  have hγ_diff : DifferentiableAt ℝ γ 0 :=
    (differentiableAt_const (vec2 t (-t))).add (differentiableAt_id.smul_const (vec2 1 0))
  have hcomp : DifferentiableAt ℝ (testFun2 ∘ γ) 0 := by rw [← hγ0] at hd; exact hd.comp 0 hγ_diff
  have heq : testFun2 ∘ γ = (abs : ℝ → ℝ) := by
    ext s
    simp only [Function.comp_apply, γ, testFun2_apply, PiLp.add_apply, PiLp.smul_apply,
      vec2_zero, vec2_one, smul_eq_mul, mul_one, mul_zero, add_zero]
    congr 1; ring
  rw [heq] at hcomp
  exact not_differentiableAt_abs_zero hcomp

/-- Third benchmark test function (bivariate Runge function)
`f₃(x, y) = 1 / (1 + 10 * (x² + y²))` on `Vec2`. -/
noncomputable def testFun3 (x : Vec2) : ℝ := 1 / (1 + 10 * (x 0 ^ 2 + x 1 ^ 2))

/-- Unapplied definitional equation for `testFun3`. -/
theorem testFun3_def : testFun3 = fun x : Vec2 ↦ 1 / (1 + 10 * (x 0 ^ 2 + x 1 ^ 2)) := by rfl

/-- Pointwise formula for `testFun3 x`. -/
@[simp, grind =] theorem testFun3_apply (x : Vec2) :
    testFun3 x = 1 / (1 + 10 * (x 0 ^ 2 + x 1 ^ 2)) := by rfl

/-- Smoothness (`C^∞`) of the Runge benchmark function `testFun3` on `Vec2`. -/
theorem contDiff_testFun3 : ContDiff ℝ (⊤ : ℕ∞) testFun3 := by
  rw [testFun3_def]
  have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec2 ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec2 ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec2 ↦ 1 + 10 * (x 0 ^ 2 + x 1 ^ 2)) :=
    contDiff_const.add (contDiff_const.mul ((hp0.pow 2).add (hp1.pow 2)))
  exact contDiff_const.div hden fun x ↦ (by positivity : 0 < 1 + 10 * (x 0 ^ 2 + x 1 ^ 2)).ne'

/-- Continuity of `testFun3` on `Vec2`. -/
theorem continuous_testFun3 : Continuous testFun3 := contDiff_testFun3.continuous

/-- Continuous restriction of `testFun3` to `paduaSquare = [-1, 1]²`. -/
noncomputable def testFun3Map : C(paduaSquare, ℝ) :=
  ⟨fun x ↦ testFun3 x.1, continuous_testFun3.comp continuous_subtype_val⟩

/-- Evaluation of `testFun3Map` on `paduaSquare`. -/
@[simp, grind =] theorem testFun3Map_apply (x : paduaSquare) : testFun3Map x = testFun3 x.1 := by
  rfl

/-- Exact uniform supremum norm `supNormOn paduaSquare testFun3 = 1`. -/
@[simp] theorem supNormOn_testFun3 : supNormOn paduaSquare testFun3 = 1 := by
  apply le_antisymm
  · refine supNormOn_le paduaSquare_nonempty fun x _ ↦ ?_
    have hden_ge : 1 ≤ 1 + 10 * (x 0 ^ 2 + x 1 ^ 2) := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hpos : 0 < testFun3 x := by rw [testFun3_apply]; positivity
    rw [abs_of_pos hpos, testFun3_apply]; exact div_le_one_of_le₀ hden_ge (by positivity)
  · have h00 : vec2 0 0 ∈ paduaSquare := by simp [mem_paduaSquare_iff, Set.mem_Icc]
    have hev : |testFun3 (vec2 0 0)| = 1 := by rw [testFun3_apply, vec2_zero, vec2_one]; norm_num
    rw [← hev]; exact abs_le_supNormOn isCompact_paduaSquare continuous_testFun3.continuousOn h00

/-- Exact uniform norm `‖testFun3Map‖ = 1` in `C(paduaSquare, ℝ)`. -/
@[simp] theorem norm_testFun3Map : ‖testFun3Map‖ = 1 := by
  rw [norm_continuousMap_eq_supNormOn paduaSquare_nonempty testFun3Map testFun3 fun _ ↦ rfl,
    supNormOn_testFun3]

/-! ### 3. Joint Intended-Domain Non-Vacuity on `friedrichsKellerTriangulation` -/

/-- `Fin (paduaDim m)`-indexed cell indices in `𝒯` of the attributed Padua triangles. -/
noncomputable def paduaTrianglesIndexFin {N : ℕ} (𝒯 : PlanarTriangulation paduaSquare N)
    (m : ℕ) : Fin (paduaDim m) → Fin N :=
  fun i ↦ paduaAttributedIndex 𝒯 ((paduaIndexEquivFin m).symm i)

/-- Unapplied definitional equation for `paduaTrianglesIndexFin`. -/
theorem paduaTrianglesIndexFin_def {N : ℕ} (𝒯 : PlanarTriangulation paduaSquare N) (m : ℕ) :
    paduaTrianglesIndexFin 𝒯 m =
      fun i ↦ paduaAttributedIndex 𝒯 ((paduaIndexEquivFin m).symm i) := by rfl

/-- Pointwise evaluation of `paduaTrianglesIndexFin 𝒯 m i`. -/
@[simp, grind =] theorem paduaTrianglesIndexFin_apply {N : ℕ}
    (𝒯 : PlanarTriangulation paduaSquare N) (m : ℕ) (i : Fin (paduaDim m)) :
    paduaTrianglesIndexFin 𝒯 m i = paduaAttributedIndex 𝒯 ((paduaIndexEquivFin m).symm i) := by
  rfl

/-- Composing `𝒯.cells` with `paduaTrianglesIndexFin 𝒯 m` recovers `paduaTrianglesFin 𝒯 m`. -/
@[simp] theorem cells_comp_paduaTrianglesIndexFin {N : ℕ} (𝒯 : PlanarTriangulation paduaSquare N)
    (m : ℕ) : 𝒯.cells ∘ paduaTrianglesIndexFin 𝒯 m = paduaTrianglesFin 𝒯 m := by rfl

/-- Equivalence between injectivity of `paduaTrianglesIndexFin 𝒯 m` and injectivity of
`paduaAttributedIndex 𝒯`. -/
theorem paduaTrianglesIndexFin_injective_iff {N : ℕ} (𝒯 : PlanarTriangulation paduaSquare N)
    (m : ℕ) :
    Function.Injective (paduaTrianglesIndexFin 𝒯 m) ↔
      Function.Injective (paduaAttributedIndex (m := m) 𝒯) := by
  constructor
  · intro h a b hab
    have heq : paduaTrianglesIndexFin 𝒯 m (paduaIndexEquivFin m a) =
        paduaTrianglesIndexFin 𝒯 m (paduaIndexEquivFin m b) := by
      simp [paduaTrianglesIndexFin_apply, hab]
    exact (paduaIndexEquivFin m).injective (h heq)
  · intro h
    rw [paduaTrianglesIndexFin_def]
    exact h.comp (paduaIndexEquivFin m).symm.injective

private lemma fk10M_hmax_lt_three_div :
    (friedrichsKellerTriangulation 10000000 (by omega)).maxEdgeLength < 3 / 10000000 := by
  rw [friedrichsKellerTriangulation_maxEdgeLength 10000000 (by omega)]
  have hs2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

private lemma fk10M_hmax_cond_two :
    (friedrichsKellerTriangulation 10000000 (by omega)).maxEdgeLength <
      min ((1 / 2 : ℝ) / (2 * paduaLebesgueConstFactor * (((2 : ℕ) : ℝ) * Real.log (2 : ℕ)) ^ 2))
        (Real.sqrt 2 * (1 - Real.cos (Real.pi / ((2 : ℕ) + 1 : ℝ)))) := by
  have hh := fk10M_hmax_lt_three_div
  refine lt_min (hh.trans ?_) (hh.trans ?_)
  · rw [paduaLebesgueConstFactor_def]
    simp only [Nat.cast_ofNat]
    have hlog_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlog_le : Real.log (2 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsq : ((2 : ℝ) * Real.log 2) ^ 2 ≤ 4 := by nlinarith
    have hden_pos : 0 < 2 * (20000 : ℝ) * ((2 : ℝ) * Real.log 2) ^ 2 := by positivity
    have hle : (1 / 320000 : ℝ) ≤ (1 / 2 : ℝ) / (2 * 20000 * ((2 : ℝ) * Real.log 2) ^ 2) := by
      rw [le_div_iff₀ hden_pos]
      linarith
    exact lt_of_lt_of_le (by norm_num : (3 / 10000000 : ℝ) < 1 / 320000) hle
  · rw [show ((2 : ℕ) + 1 : ℝ) = 3 by norm_num, Real.cos_pi_div_three]
    have hs2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith

private lemma fk10M_hmax_cond_three :
    (friedrichsKellerTriangulation 10000000 (by omega)).maxEdgeLength <
      min ((1 / 2 : ℝ) / (2 * paduaLebesgueConstFactor * (((3 : ℕ) : ℝ) * Real.log (3 : ℕ)) ^ 2))
        (Real.sqrt 2 * (1 - Real.cos (Real.pi / ((3 : ℕ) + 1 : ℝ)))) := by
  have hh := fk10M_hmax_lt_three_div
  refine lt_min (hh.trans ?_) (hh.trans ?_)
  · rw [paduaLebesgueConstFactor_def]
    simp only [Nat.cast_ofNat]
    have hlog_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    have hlog_le : Real.log (3 : ℝ) ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hsq : ((3 : ℝ) * Real.log 3) ^ 2 ≤ 36 := by nlinarith
    have hden_pos : 0 < 2 * (20000 : ℝ) * ((3 : ℝ) * Real.log 3) ^ 2 := by positivity
    have hle : (1 / 2880000 : ℝ) ≤ (1 / 2 : ℝ) / (2 * 20000 * ((3 : ℝ) * Real.log 3) ^ 2) := by
      rw [le_div_iff₀ hden_pos]
      linarith
    exact lt_of_lt_of_le (by norm_num : (3 / 10000000 : ℝ) < 1 / 2880000) hle
  · rw [show ((3 : ℕ) + 1 : ℝ) = 4 by norm_num, Real.cos_pi_div_four]
    have hs2_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2_lt : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith

/-- Explicit verification of the Friedrichs–Keller trigonometric degree bound
`m < π / arccos ((n - 2) / n) - 1` at `n = 10000000` and `m = 2`. -/
theorem friedrichsKeller_10M_arccos_cond_two :
    ((2 : ℕ) : ℝ) <
      Real.pi / Real.arccos ((((10000000 : ℕ) : ℝ) - 2) / ((10000000 : ℕ) : ℝ)) - 1 := by
  rw [← friedrichsKellerTriangulation_cond_iff 10000000 (by omega) 2]
  have hlt := fk10M_hmax_cond_two.trans_le (min_le_right _ _)
  have hnn : 0 ≤ (friedrichsKellerTriangulation 10000000 (by omega)).maxEdgeLength := by
    rw [friedrichsKellerTriangulation_maxEdgeLength 10000000 (by omega)]; positivity
  have hsq := pow_lt_pow_left₀ hlt hnn (by norm_num : 2 ≠ 0)
  rwa [mul_pow, Real.sq_sqrt (by norm_num)] at hsq

/-- Explicit verification of the Friedrichs–Keller trigonometric degree bound
`m < π / arccos ((n - 2) / n) - 1` at `n = 10000000` and `m = 3`. -/
theorem friedrichsKeller_10M_arccos_cond_three :
    ((3 : ℕ) : ℝ) <
      Real.pi / Real.arccos ((((10000000 : ℕ) : ℝ) - 2) / ((10000000 : ℕ) : ℝ)) - 1 := by
  rw [← friedrichsKellerTriangulation_cond_iff 10000000 (by omega) 3]
  have hlt := fk10M_hmax_cond_three.trans_le (min_le_right _ _)
  have hnn : 0 ≤ (friedrichsKellerTriangulation 10000000 (by omega)).maxEdgeLength := by
    rw [friedrichsKellerTriangulation_maxEdgeLength 10000000 (by omega)]; positivity
  have hsq := pow_lt_pow_left₀ hlt hnn (by norm_num : 2 ≠ 0)
  rwa [mul_pow, Real.sq_sqrt (by norm_num)] at hsq

/-- Joint intended-domain non-vacuity on the Friedrichs–Keller triangulation
`friedrichsKellerTriangulation 10000000` with `m = 2`, `d = 3`, `α = 1 / 2`,
`K = paduaLebesgueConstFactor`, and `B = cheb2DBasis 3`: simultaneously establishes injective
Padua triangle attribution, exact histopolation unisolvence at both `m = 2` and `d = 3`,
operator-norm equality and `O((ln m)²)` Lebesgue bound for Padua histopolation, full column and
row rank of the histopolation-regression collocation matrices, QR elimination and sharp
`ζ₃ + η₃` operator-norm bound for `histopolationRegressionCLM`, and discrete Fekete triangle
existence. -/
theorem joint_padua_friedrichsKeller_nonvacuity :
    let hn : 1 ≤ 10000000 := by omega
    let 𝒯 : PlanarTriangulation paduaSquare (2 * 10000000 ^ 2) :=
      friedrichsKellerTriangulation 10000000 hn
    let B := cheb2DBasis 3
    let tSub := paduaTrianglesIndexFin 𝒯 2
    let e : Fin (paduaDim 2) ⊕ Fin (paduaDim 3 - paduaDim 2) ≃ Fin (paduaDim 3) :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (paduaDim_mono (by omega : 2 ≤ 3))))
    Function.Injective (paduaAttributedIndex (m := 2) 𝒯) ∧
    Function.Injective (paduaTriangle (m := 2) 𝒯) ∧
    (∃ (huni2 : IsHistopolationUnisolvent 2 (paduaTrianglesFin 𝒯 2))
        (_huni3 : IsHistopolationUnisolvent 3 (paduaTrianglesFin 𝒯 3)),
      ‖histopolationCLM huni2 (paduaTrianglesFin_subset_paduaSquare 𝒯 2)‖ =
        histopolationLebesgueConst paduaSquare 2 (paduaTrianglesFin 𝒯 2) huni2 ∧
      histopolationLebesgueConst paduaSquare 2 (paduaTrianglesFin 𝒯 2) huni2 ≤
        (paduaLebesgueConstFactor / (1 - 1 / 2)) * (Real.log (2 : ℕ)) ^ 2) ∧
    Function.Injective (collocationMatrix (fun j ↦ (B j).1) 𝒯.cells).mulVec ∧
    Function.Surjective (collocationMatrix (fun j ↦ (B j).1) (𝒯.cells ∘ tSub)).mulVec ∧
    (∃ (Q R₁ : Matrix (Fin (paduaDim 2)) (Fin (paduaDim 2)) ℝ)
        (R₂ : Matrix (Fin (paduaDim 2)) (Fin (paduaDim 3 - paduaDim 2)) ℝ),
      let W := collocationMatrix (fun j ↦ (B j).1) 𝒯.cells
      let C := collocationMatrix (fun j ↦ (B j).1) (𝒯.cells ∘ tSub)
      let W₁ := W.submatrix id (e ∘ Sum.inl)
      let W₂ := W.submatrix id (e ∘ Sum.inr)
      let A := W₂ - W₁ * R₁⁻¹ * R₂
      let η₃ := matrixOneNorm ((Aᵀ * A)⁻¹ * Aᵀ) *
        (((2 * 10000000 ^ 2 - paduaDim 2 : ℕ) : ℝ) +
          (paduaDim 2 : ℝ) * matrixOneNorm (W₁ * R₁⁻¹ * Qᵀ))
      let ζ₃ := matrixOneNorm R₁⁻¹ *
        ((paduaDim 2 : ℝ) * matrixOneNorm Qᵀ + matrixOneNorm R₂ * η₃)
      Qᵀ * Q = 1 ∧ IsUnit R₁.det ∧
      (∀ i j : Fin (paduaDim 2), j < i → R₁ i j = 0) ∧
      Q * R₁ = C.submatrix id (e ∘ Sum.inl) ∧
      Q * R₂ = C.submatrix id (e ∘ Sum.inr) ∧
      ‖histopolationRegressionCLM B 𝒯.cells tSub 𝒯.closedInterior_subset‖ ≤ ζ₃ + η₃) ∧
    (∃ ι : Fin (paduaDim 3) ↪ Fin (2 * 10000000 ^ 2),
      IsFeketeTrianglesOn
        (Set.range fun κ : Fin (paduaDim 3) → Fin (2 * 10000000 ^ 2) ↦ 𝒯.cells ∘ κ)
        (𝒯.cells ∘ ι)) := by
  let hn : 1 ≤ 10000000 := by omega
  let 𝒯 : PlanarTriangulation paduaSquare (2 * 10000000 ^ 2) :=
    friedrichsKellerTriangulation 10000000 hn
  let B := cheb2DBasis 3
  let tSub := paduaTrianglesIndexFin 𝒯 2
  have h23 : 2 ≤ 3 := by omega
  let e : Fin (paduaDim 2) ⊕ Fin (paduaDim 3 - paduaDim 2) ≃ Fin (paduaDim 3) :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (paduaDim_mono h23)))
  change Function.Injective (paduaAttributedIndex (m := 2) 𝒯) ∧ _
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨hinj2_idx, hinj2_tri, huni2⟩ :=
    paduaTriangle_unisolvent_of_hmax_factor 𝒯 (le_refl 2) hα0 hα1 fk10M_hmax_cond_two
  obtain ⟨_, _, huni3⟩ :=
    paduaTriangle_unisolvent_of_hmax_factor 𝒯 (by omega : 2 ≤ 3) hα0 hα1 fk10M_hmax_cond_three
  have hdisj2 := (pairwise_disjoint_interior_iff_volume_inter_eq_zero (paduaTrianglesFin 𝒯 2)).mp
    (pairwise_disjoint_interior_paduaTrianglesFin 𝒯 hinj2_idx)
  have hnorm_eq := norm_histopolationCLM_eq_lebesgueConst huni2
    (paduaTrianglesFin_subset_paduaSquare 𝒯 2) hdisj2
  have hleb_le := paduaHistopolationLebesgueConst_le_factor 𝒯 (le_refl 2) hα0 hα1
    fk10M_hmax_cond_two
  have hW_inj : Function.Injective (collocationMatrix (fun j ↦ (B j).1) 𝒯.cells).mulVec :=
    collocationMatrix_injective_of_isUnisolvent B 𝒯.cells (paduaTrianglesIndexFin 𝒯 3)
      (by rwa [cells_comp_paduaTrianglesIndexFin])
  have htSub_cells : 𝒯.cells ∘ tSub = paduaTrianglesFin 𝒯 2 :=
    cells_comp_paduaTrianglesIndexFin 𝒯 2
  have hC_surj : Function.Surjective
      (collocationMatrix (fun j ↦ (B j).1) (𝒯.cells ∘ tSub)).mulVec := by
    rw [htSub_cells]
    exact collocationMatrix_surjective_of_isUnisolvent h23 B (paduaTrianglesFin 𝒯 2) huni2
  have he_inl : ∀ j : Fin (paduaDim 2),
      (e ∘ Sum.inl) j = Fin.castLE (paduaDim_mono h23) j := fun j ↦ by
    ext
    simp [e]
  let C := collocationMatrix (fun j ↦ (B j).1) (𝒯.cells ∘ tSub)
  let C₁ := C.submatrix id (e ∘ Sum.inl)
  let C₂ := C.submatrix id (e ∘ Sum.inr)
  have hC₁_eq : C₁ = collocationMatrix
      (fun j : Fin (paduaDim 2) ↦ (B (Fin.castLE (paduaDim_mono h23) j)).1)
      (paduaTrianglesFin 𝒯 2) := by
    ext i j
    simp only [C₁, C, Matrix.submatrix_apply, id_eq, collocationMatrix_apply, he_inl j,
      htSub_cells]
  have hC₁_unit : IsUnit C₁.det := by
    rw [hC₁_eq]
    exact isUnit_leadingBlock_of_isUnisolvent h23 B (fun j ↦ cheb2DBasis_castLE_mem h23 j)
      (paduaTrianglesFin 𝒯 2) huni2
  obtain ⟨Q, R₁, R₂, hQTQ, hR₁_unit, hR₁_tri, hQR₁, hQR₂⟩ :=
    exists_qr_of_isUnit C₁ hC₁_unit C₂
  have htSub_inj : Function.Injective tSub :=
    (paduaTrianglesIndexFin_injective_iff 𝒯 2).mpr hinj2_idx
  have hreg_bd := histopolationRegressionCLM_norm_le_sharp paduaSquare_nonempty B
    (supNormOn_cheb2DBasis_le_one 3) 𝒯.cells tSub htSub_inj 𝒯.closedInterior_subset e hW_inj
    Q R₁ R₂ hQTQ hR₁_unit hQR₁ hQR₂
  obtain ⟨ι, hfek⟩ := exists_discrete_isFeketeTrianglesOn B 𝒯.cells hW_inj
  exact ⟨hinj2_idx, hinj2_tri, ⟨huni2, huni3, hnorm_eq, hleb_le⟩, hW_inj, hC_surj,
    ⟨Q, R₁, R₂, hQTQ, hR₁_unit, hR₁_tri, hQR₁, hQR₂, hreg_bd⟩, ⟨ι, hfek⟩⟩

/-! ### 4. Exact 7-Triangle Counterexample to the Literal `D`-Formula Operator-Norm Bound -/

private noncomputable def mkTri2OfCross (v₀ v₁ v₂ : Vec2)
    (hdet : cross2D (v₁ - v₀) (v₂ - v₀) ≠ 0) : Tri2 where
  points := ![v₀, v₁, v₂]
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ ![v₀, v₁, v₂] 0,
      Fintype.linearIndependent_iff]
    intro c hc j
    let i1 : {k : Fin 3 // k ≠ 0} := ⟨1, by decide⟩
    let i2 : {k : Fin 3 // k ≠ 0} := ⟨2, by decide⟩
    have huniv : (Finset.univ : Finset {k : Fin 3 // k ≠ 0}) = {i1, i2} := by
      ext ⟨k, hk⟩; fin_cases k <;> simp [i1, i2] at hk ⊢
    rw [huniv, Finset.sum_pair (by decide : i1 ≠ i2)] at hc
    have hc0 := congrArg (fun u : Vec2 ↦ u 0) hc
    have hc1 := congrArg (fun u : Vec2 ↦ u 1) hc
    simp only [i1, i2, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      PiLp.zero_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hc0 hc1
    have hcr : (v₁ 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (v₂ 0 - v₀ 0) ≠ 0 := by
      simpa [cross2D_def] using hdet
    have hmul1 : c i1 * ((v₁ 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (v₂ 0 - v₀ 0)) = 0 := by
      linear_combination (v₂ 1 - v₀ 1) * hc0 - (v₂ 0 - v₀ 0) * hc1
    have hmul2 : c i2 * ((v₁ 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (v₂ 0 - v₀ 0)) = 0 := by
      linear_combination -(v₁ 1 - v₀ 1) * hc0 + (v₁ 0 - v₀ 0) * hc1
    rcases j with ⟨k, hk⟩; fin_cases k
    · exact absurd rfl hk
    · exact (mul_eq_zero.mp hmul1).resolve_right hcr
    · exact (mul_eq_zero.mp hmul2).resolve_right hcr

/-- Explicit 7-triangle family in `paduaSquare = [-1, 1]²` with rational vertices and centroids
`(0, 0)`, `(38/45, 0)`, `(41/45, 0)`, `(44/45, 0)`, `(0, 38/45)`, `(0, 41/45)`, `(0, 44/45)`. -/
noncomputable def literalBoundCounterTri (i : Fin 7) : Tri2 :=
  match i.1 with
  | 0 => mkTri2OfCross (vec2 (-1) (-1)) (vec2 (1 / 2) (3 / 10)) (vec2 (1 / 2) (7 / 10))
      (by simp [cross2D_def]; norm_num)
  | 1 => mkTri2OfCross (vec2 (4 / 5) 0) (vec2 (13 / 15) (-1 / 10)) (vec2 (13 / 15) (1 / 10))
      (by simp [cross2D_def]; norm_num)
  | 2 => mkTri2OfCross (vec2 (13 / 15) 0) (vec2 (14 / 15) (-1 / 10)) (vec2 (14 / 15) (1 / 10))
      (by simp [cross2D_def]; norm_num)
  | 3 => mkTri2OfCross (vec2 (14 / 15) 0) (vec2 1 (-1 / 10)) (vec2 1 (1 / 10))
      (by simp [cross2D_def]; norm_num)
  | 4 => mkTri2OfCross (vec2 0 (4 / 5)) (vec2 (-1 / 10) (13 / 15)) (vec2 (1 / 10) (13 / 15))
      (by simp [cross2D_def]; norm_num)
  | 5 => mkTri2OfCross (vec2 0 (13 / 15)) (vec2 (-1 / 10) (14 / 15)) (vec2 (1 / 10) (14 / 15))
      (by simp [cross2D_def]; norm_num)
  | _ => mkTri2OfCross (vec2 0 (14 / 15)) (vec2 (-1 / 10) 1) (vec2 (1 / 10) 1)
      (by simp [cross2D_def]; norm_num)

/-- Unapplied definitional equation for `literalBoundCounterTri`. -/
theorem literalBoundCounterTri_def :
    literalBoundCounterTri = fun i : Fin 7 ↦ literalBoundCounterTri i := by rfl

private noncomputable def litCounterBox (i : Fin 7) : ℝ × ℝ × ℝ × ℝ :=
  match i.1 with
  | 0 => (-1, 1 / 2, -1, 7 / 10)
  | 1 => (4 / 5, 13 / 15, -1 / 10, 1 / 10)
  | 2 => (13 / 15, 14 / 15, -1 / 10, 1 / 10)
  | 3 => (14 / 15, 1, -1 / 10, 1 / 10)
  | 4 => (-1 / 10, 1 / 10, 4 / 5, 13 / 15)
  | 5 => (-1 / 10, 1 / 10, 13 / 15, 14 / 15)
  | _ => (-1 / 10, 1 / 10, 14 / 15, 1)

private lemma literalBoundCounterTri_mem_box (i : Fin 7) {x : Vec2}
    (hx : x ∈ (literalBoundCounterTri i).closedInterior) :
    (litCounterBox i).1 ≤ x 0 ∧ x 0 ≤ (litCounterBox i).2.1 ∧
      (litCounterBox i).2.2.1 ≤ x 1 ∧ x 1 ≤ (litCounterBox i).2.2.2 := by
  let B : Set Vec2 := {y : Vec2 |
    y 0 ∈ Set.Icc (litCounterBox i).1 (litCounterBox i).2.1 ∧
      y 1 ∈ Set.Icc (litCounterBox i).2.2.1 (litCounterBox i).2.2.2}
  have hconv : Convex ℝ B := fun _ hu _ hv _ _ ha hb hab ↦
    ⟨convex_Icc _ _ hu.1 hv.1 ha hb hab, convex_Icc _ _ hu.2 hv.2 ha hb hab⟩
  rw [← Affine.Simplex.convexHull_eq_closedInterior] at hx
  have hmem : x ∈ B := convexHull_min (by
    rintro _ ⟨v, rfl⟩
    fin_cases i <;> fin_cases v <;>
      simp [B, Set.mem_Icc, literalBoundCounterTri, mkTri2OfCross, litCounterBox] <;> norm_num)
    hconv hx
  exact ⟨hmem.1.1, hmem.1.2, hmem.2.1, hmem.2.2⟩

/-- Every triangle in `literalBoundCounterTri` has closed interior contained in `paduaSquare`. -/
theorem literalBoundCounterTri_subset_paduaSquare (i : Fin 7) :
    (literalBoundCounterTri i).closedInterior ⊆ paduaSquare := fun x hx ↦ by
  have hb := literalBoundCounterTri_mem_box i hx
  rw [mem_paduaSquare_iff, Set.mem_Icc, Set.mem_Icc]
  fin_cases i <;> simp only [litCounterBox] at hb <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma literalBoundCounterTri_barycenter (i : Fin 7) :
    FiniteElement.simplexBarycenter (literalBoundCounterTri i) 0 =
      (![0, 38 / 45, 41 / 45, 44 / 45, 0, 0, 0] : Fin 7 → ℝ) i ∧
    FiniteElement.simplexBarycenter (literalBoundCounterTri i) 1 =
      (![0, 0, 0, 0, 38 / 45, 41 / 45, 44 / 45] : Fin 7 → ℝ) i := by
  rw [FiniteElement.simplexBarycenter_eq_sum]
  fin_cases i <;>
    simp [Fin.sum_univ_three, literalBoundCounterTri, mkTri2OfCross] <;> norm_num

private lemma disjoint_interior_of_sep {S T : Set Vec2} (c : Fin 2) (α : ℝ)
    (hS : ∀ x ∈ S, x c ≤ α) (hT : ∀ x ∈ T, α ≤ x c) :
    Disjoint (interior S) (interior T) := by
  rw [Set.disjoint_left]
  intro p hpS hpT
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter isOpen_interior) p ⟨hpS, hpT⟩
  let e : Vec2 := if c = 0 then vec2 1 0 else vec2 0 1
  have he_norm : ‖e‖ = 1 := by
    fin_cases c <;> simp [e, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have he_c : e c = 1 := by fin_cases c <;> simp [e]
  have hp_plus : p + (r / 2) • e ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he_norm, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hp_minus : p - (r / 2) • e ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he_norm, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hle := hS _ (interior_subset (hball hp_plus).1)
  have hge := hT _ (interior_subset (hball hp_minus).2)
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he_c, mul_one] at hle hge
  linarith

private lemma litCounterBox_sep {i j : Fin 7} (hij : i < j) :
    (litCounterBox i).2.1 ≤ (litCounterBox j).1 ∨
      (litCounterBox i).2.2.2 ≤ (litCounterBox j).2.2.1 := by
  fin_cases i <;> fin_cases j <;> simp [litCounterBox] at hij ⊢ <;> norm_num

/-- Polygonal domain `Ω₇ = ⋃ i : Fin 7, (literalBoundCounterTri i).closedInterior` in `[-1, 1]²`. -/
noncomputable def literalBoundCounterDomain : Set Vec2 :=
  ⋃ i : Fin 7, (literalBoundCounterTri i).closedInterior

/-- Unapplied definitional equation for `literalBoundCounterDomain`. -/
theorem literalBoundCounterDomain_def :
    literalBoundCounterDomain = ⋃ i : Fin 7, (literalBoundCounterTri i).closedInterior := by rfl

/-- Compactness of `literalBoundCounterDomain`. -/
instance instCompactSpaceLiteralBoundCounterDomain : CompactSpace literalBoundCounterDomain :=
  isCompact_iff_compactSpace.mp
    (isCompact_iUnion fun i ↦ FiniteElement.isCompact_closedInterior (literalBoundCounterTri i))

/-- Nonemptiness of `literalBoundCounterDomain` (witnessed by `(-1, -1)`). -/
theorem literalBoundCounterDomain_nonempty : literalBoundCounterDomain.Nonempty := by
  refine ⟨vec2 (-1) (-1), Set.mem_iUnion.mpr ⟨0, ?_⟩⟩
  rw [← Affine.Simplex.convexHull_eq_closedInterior]
  exact subset_convexHull ℝ _ ⟨0, rfl⟩

/-- Genuine `PlanarTriangulation` structure formed by `literalBoundCounterTri` on
`literalBoundCounterDomain`. -/
noncomputable def literalBoundCounterTriangulation :
    PlanarTriangulation literalBoundCounterDomain 7 where
  cells := literalBoundCounterTri
  cells_injective i j hij := by
    by_cases heq : i = j
    · exact heq
    · exfalso
      have h0 := (literalBoundCounterTri_barycenter i).1
      have h1 := (literalBoundCounterTri_barycenter i).2
      rw [hij, (literalBoundCounterTri_barycenter j).1] at h0
      rw [hij, (literalBoundCounterTri_barycenter j).2] at h1
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl heq | (revert h0 h1; norm_num)
  union_eq := rfl
  pairwise_disjoint_interior := by
    have hsep : ∀ {i j : Fin 7}, i < j →
        Disjoint (interior (literalBoundCounterTri i).closedInterior)
          (interior (literalBoundCounterTri j).closedInterior) := fun {i j} hij ↦ by
      rcases litCounterBox_sep hij with hx_sep | hy_sep
      · exact disjoint_interior_of_sep 0 (litCounterBox i).2.1
          (fun x hx ↦ (literalBoundCounterTri_mem_box i hx).2.1)
          (fun x hx ↦ hx_sep.trans (literalBoundCounterTri_mem_box j hx).1)
      · exact disjoint_interior_of_sep 1 (litCounterBox i).2.2.2
          (fun x hx ↦ (literalBoundCounterTri_mem_box i hx).2.2.2)
          (fun x hx ↦ hy_sep.trans (literalBoundCounterTri_mem_box j hx).2.2.1)
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hsep hlt
    · exact absurd rfl hij
    · exact (hsep hgt).symm

/-- The cells of `literalBoundCounterTriangulation` equal `literalBoundCounterTri`. -/
@[simp]
theorem literalBoundCounterTriangulation_cells :
    literalBoundCounterTriangulation.cells = literalBoundCounterTri := by rfl

/-- Every cell of `literalBoundCounterTriangulation` is contained in `paduaSquare`. -/
theorem literalBoundCounterTriangulation_subset_paduaSquare (i : Fin 7) :
    (literalBoundCounterTriangulation.cells i).closedInterior ⊆ paduaSquare :=
  literalBoundCounterTri_subset_paduaSquare i

private lemma evalVec2_cheb2DBasis_one (j : Fin (paduaDim 1)) (x : Vec2) :
    evalVec2 (cheb2DBasis 1 j).1 x =
      if j.1 = 0 then 1 else if j.1 = 1 then x 1 else x 0 := by
  have hj0 : (gradedBivIdx 1 ⟨0, by decide⟩).1 = ![0, 0] := by
    apply bivCantorRank_injective
    rw [bivCantorRank_gradedBivIdx]; decide
  have hj1 : (gradedBivIdx 1 ⟨1, by decide⟩).1 = ![0, 1] := by
    apply bivCantorRank_injective
    rw [bivCantorRank_gradedBivIdx]; decide
  have hj2 : (gradedBivIdx 1 ⟨2, by decide⟩).1 = ![1, 0] := by
    apply bivCantorRank_injective
    rw [bivCantorRank_gradedBivIdx]; decide
  rw [evalVec2_cheb2DBasis]
  fin_cases j
  · simp [hj0]
  · simp [hj1]
  · simp [hj2]

/-- Exact 7-triangle rational counterexample refuting the literal `D`-formula operator-norm bound
`‖Π̂_d‖_op ≤ ζ_d(D) + η_d(D)` when `N > D + M`: at `d = 1`, `M = 1`, `D = paduaDim 1 = 3`,
`K = 2`, `N = 7` with `B = cheb2DBasis 1` (unit uniform norm on both `paduaSquare = [-1, 1]²` and
`literalBoundCounterDomain`), `W` has full column rank, `C₁` is invertible, and for **every**
orthogonal QR factorization `(Q, R₁, R₂)` of `C`, the literal `D`-formula evaluates to
`ζ₁(D) + η₁(D) = 8287 / 1687`, whereas the operator norm satisfies `9067 / 1687 ≤ ‖Π̂₁‖_op` on both
`paduaSquare` and `literalBoundCounterDomain`. -/
theorem histopolationRegressionCLM_norm_gt_literal_D :
    let B := cheb2DBasis 1
    let t := literalBoundCounterTriangulation.cells
    let tSub : Fin 1 → Fin 7 := fun _ ↦ 0
    let e : Fin 1 ⊕ Fin 2 ≃ Fin (paduaDim 1) := finSumFinEquiv
    let W := collocationMatrix (fun j ↦ (B j).1) t
    let C := collocationMatrix (fun j ↦ (B j).1) (t ∘ tSub)
    let W₁ := W.submatrix id (e ∘ Sum.inl)
    let W₂ := W.submatrix id (e ∘ Sum.inr)
    (∀ j : Fin (paduaDim 1), supNormOn paduaSquare (evalVec2 (B j).1) = 1) ∧
    (∀ j : Fin (paduaDim 1), supNormOn literalBoundCounterDomain (evalVec2 (B j).1) = 1) ∧
    Function.Injective W.mulVec ∧
    Function.Surjective C.mulVec ∧
    IsUnit (C.submatrix id (e ∘ Sum.inl)).det ∧
    ∀ (Q R₁ : Matrix (Fin 1) (Fin 1) ℝ) (R₂ : Matrix (Fin 1) (Fin 2) ℝ),
      Qᵀ * Q = 1 → IsUnit R₁.det →
      Q * R₁ = C.submatrix id (e ∘ Sum.inl) →
      Q * R₂ = C.submatrix id (e ∘ Sum.inr) →
        let A := W₂ - W₁ * R₁⁻¹ * R₂
        let η₁ := matrixOneNorm ((Aᵀ * A)⁻¹ * Aᵀ) *
          (((paduaDim 1 : ℕ) : ℝ) + (1 : ℝ) * matrixOneNorm (W₁ * R₁⁻¹ * Qᵀ))
        let ζ₁ := matrixOneNorm R₁⁻¹ * ((1 : ℝ) * matrixOneNorm Qᵀ + matrixOneNorm R₂ * η₁)
        ζ₁ + η₁ = 8287 / 1687 ∧
        (9067 / 1687 : ℝ) ≤
          ‖histopolationRegressionCLM B t tSub
            literalBoundCounterTriangulation_subset_paduaSquare‖ ∧
        (9067 / 1687 : ℝ) ≤
          ‖histopolationRegressionCLM B t tSub
            literalBoundCounterTriangulation.closedInterior_subset‖ := by
  intro B t tSub e W C W₁ W₂
  let j₀ : Fin (paduaDim 1) := ⟨0, by decide⟩
  let j₁ : Fin (paduaDim 1) := ⟨1, by decide⟩
  let j₂ : Fin (paduaDim 1) := ⟨2, by decide⟩
  have hsum3 : ∀ q : Fin (paduaDim 1) → ℝ,
      (∑ j : Fin (paduaDim 1), q j) = q j₀ + q j₁ + q j₂ := fun q ↦ by
    have huniv3 : (Finset.univ : Finset (Fin (paduaDim 1))) = {j₀, j₁, j₂} := by
      ext j; fin_cases j <;> decide
    rw [huniv3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, ← add_assoc]
  have hj_val : j₀.1 = 0 ∧ j₁.1 = 1 ∧ j₂.1 = 2 := ⟨rfl, rfl, rfl⟩
  have hW_entry : ∀ (i : Fin 7) (j : Fin (paduaDim 1)), W i j =
      if j.1 = 0 then 1
      else if j.1 = 1 then (![0, 0, 0, 0, 38 / 45, 41 / 45, 44 / 45] : Fin 7 → ℝ) i
      else (![0, 38 / 45, 41 / 45, 44 / 45, 0, 0, 0] : Fin 7 → ℝ) i := fun i j ↦ by
    change triangleAvg (literalBoundCounterTri i) (evalVec2 (B j).1) = _
    rw [triangleAvg_evalVec2_eq_barycenter _ (B j).2, evalVec2_cheb2DBasis_one,
      (literalBoundCounterTri_barycenter i).1, (literalBoundCounterTri_barycenter i).2]
  have hC_entry : ∀ j : Fin (paduaDim 1), C 0 j = if j.1 = 0 then 1 else 0 := fun j ↦ by
    change W 0 j = _
    rw [hW_entry 0 j]; fin_cases j <;> simp
  have hW₁_entry : ∀ i : Fin 7, W₁ i 0 = 1 := fun i ↦ hW_entry i j₀
  have hW₂_entry : ∀ (i : Fin 7) (r : Fin 2), W₂ i r =
      if r.1 = 0 then (![0, 0, 0, 0, 38 / 45, 41 / 45, 44 / 45] : Fin 7 → ℝ) i
      else (![0, 38 / 45, 41 / 45, 44 / 45, 0, 0, 0] : Fin 7 → ℝ) i := fun i r ↦ by
    fin_cases r
    · exact hW_entry i j₁
    · exact hW_entry i j₂
  have hW_inj : Function.Injective W.mulVec := by
    intro u v huv
    have h0 := congrFun huv 0
    have h3 := congrFun huv 3
    have h6 := congrFun huv 6
    simp only [Matrix.mulVec, dotProduct, hsum3, hW_entry, hj_val.1, hj_val.2.1, hj_val.2.2,
      ↓reduceIte, one_ne_zero, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide] at h0 h3 h6
    dsimp at h0 h3 h6
    ext j; fin_cases j
    · exact (by linarith : u j₀ = v j₀)
    · exact (by linarith : u j₁ = v j₁)
    · exact (by linarith : u j₂ = v j₂)
  have hC₁_eq : C.submatrix id (e ∘ Sum.inl) = 1 := by
    ext i j; fin_cases i; fin_cases j
    exact hC_entry j₀
  have hC₂_eq : C.submatrix id (e ∘ Sum.inr) = 0 := by
    ext i r; fin_cases i; fin_cases r
    · exact hC_entry j₁
    · exact hC_entry j₂
  have hC_surj : Function.Surjective C.mulVec := fun y ↦ by
    refine ⟨fun j ↦ if j.1 = 0 then y 0 else 0, funext fun i ↦ ?_⟩
    fin_cases i
    simp [Matrix.mulVec, dotProduct, hsum3, hC_entry, hj_val.1, hj_val.2.1, hj_val.2.2]
  have hB_dom : ∀ j : Fin (paduaDim 1),
      supNormOn literalBoundCounterDomain (evalVec2 (B j).1) = 1 := fun j ↦ by
    refine le_antisymm ?_ ?_
    · refine supNormOn_le literalBoundCounterDomain_nonempty fun x hx ↦ ?_
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact (abs_le_supNormOn isCompact_paduaSquare (continuous_evalVec2 (B j).1).continuousOn
        (literalBoundCounterTri_subset_paduaSquare i hi)).trans (supNormOn_cheb2DBasis_le_one 1 j)
    · have hmem : vec2 (-1) (-1) ∈ literalBoundCounterDomain :=
        Set.mem_iUnion.mpr ⟨0, by
          rw [← Affine.Simplex.convexHull_eq_closedInterior]
          exact subset_convexHull ℝ _ ⟨0, rfl⟩⟩
      have hev : |evalVec2 (B j).1 (vec2 (-1) (-1))| = 1 := by
        rw [evalVec2_cheb2DBasis_one]
        fin_cases j <;> simp
      rw [← hev]
      exact abs_le_supNormOn (isCompact_iff_compactSpace.mpr inferInstance)
        (continuous_evalVec2 (B j).1).continuousOn hmem
  refine ⟨supNormOn_cheb2DBasis 1, hB_dom, hW_inj, hC_surj,
    by rw [hC₁_eq, Matrix.det_one]; exact isUnit_one, ?_⟩
  intro Q R₁ R₂ hQTQ hR₁ hQR₁ hQR₂ A η₁ ζ₁
  rw [hC₁_eq] at hQR₁
  rw [hC₂_eq] at hQR₂
  have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQTQ
  have hQ_sq : (Q 0 0) ^ 2 = 1 := by
    have h := congrFun (congrFun hQTQ 0) 0
    simpa [Matrix.mul_apply, sq] using h
  have hQ_abs : |Q 0 0| = 1 := by
    rcases sq_eq_one_iff.mp hQ_sq with h | h <;> simp [h]
  have hR₁_inv : R₁⁻¹ = Q := by
    have hmul : Q * R₁ = 1 := hQR₁
    calc R₁⁻¹ = 1 * R₁⁻¹ := (Matrix.one_mul _).symm
      _ = (Q * R₁) * R₁⁻¹ := by rw [hmul]
      _ = Q * (R₁ * R₁⁻¹) := Matrix.mul_assoc _ _ _
      _ = Q := by rw [Matrix.mul_nonsing_inv _ hR₁, Matrix.mul_one]
  have hR₂_zero : R₂ = 0 := by
    calc R₂ = 1 * R₂ := (Matrix.one_mul _).symm
      _ = (Qᵀ * Q) * R₂ := by rw [hQTQ]
      _ = Qᵀ * (Q * R₂) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hQR₂, Matrix.mul_zero]
  have hA_eq : A = W₂ := by
    dsimp only [A]; rw [hR₂_zero, Matrix.mul_zero, sub_zero]
  have hR₁inv_QT : R₁⁻¹ * Qᵀ = 1 := by rw [hR₁_inv]; exact hQQT
  have hATA : W₂ᵀ * W₂ = ((1687 / 675 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    ext r s
    rw [Matrix.mul_apply]
    fin_cases r <;> fin_cases s <;>
      simp [Fin.sum_univ_seven, hW₂_entry] <;> norm_num
  have hATA_inv : (W₂ᵀ * W₂)⁻¹ = ((675 / 1687 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [hATA]
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := (1687 / 675 : ℝ) • 1
    let M₂ : Matrix (Fin 2) (Fin 2) ℝ := (675 / 1687 : ℝ) • 1
    have h12 : M₂ * M₁ = 1 := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [M₁, M₂, Matrix.mul_apply]
    have hunit : IsUnit M₁.det := isUnit_iff_exists_inv.mpr
      ⟨M₂.det, by rw [mul_comm, ← Matrix.det_mul, h12, Matrix.det_one]⟩
    calc M₁⁻¹ = (M₂ * M₁) * M₁⁻¹ := by rw [h12, Matrix.one_mul]
      _ = M₂ * (M₁ * M₁⁻¹) := Matrix.mul_assoc _ _ _
      _ = M₂ := by rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
  have hP_entry : ∀ (r : Fin 2) (i : Fin 7),
      (((W₂ᵀ * W₂)⁻¹ * W₂ᵀ) r i) = (675 / 1687 : ℝ) * W₂ i r := fun r i ↦ by
    rw [hATA_inv, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.transpose_apply,
      smul_eq_mul]
  have h1norm_le : ∀ {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) {C₀ : ℝ},
      0 ≤ C₀ → (∀ j : Fin c, ∑ i : Fin r, |M i j| ≤ C₀) → matrixOneNorm M ≤ C₀ := by
    intro r c M C₀ hC₀ hcol
    by_cases hc : 0 < c
    · rw [show matrixOneNorm M = (Finset.univ : Finset (Fin c)).sup'
          ⟨⟨0, hc⟩, Finset.mem_univ _⟩ (fun j ↦ ∑ i : Fin r, |M i j|) from
        dite_eq_left_of_eq_true (eq_true hc)]
      exact Finset.sup'_le _ _ fun j _ ↦ hcol j
    · rw [show matrixOneNorm M = 0 from dite_eq_right_of_eq_false (eq_false hc)]; exact hC₀
  have hP_norm : matrixOneNorm ((Aᵀ * A)⁻¹ * Aᵀ) = 660 / 1687 := by
    rw [hA_eq]
    have hcol : ∀ i : Fin 7, (∑ r : Fin 2, |((W₂ᵀ * W₂)⁻¹ * W₂ᵀ) r i|) =
        (![0, 570 / 1687, 615 / 1687, 660 / 1687, 570 / 1687, 615 / 1687, 660 / 1687] :
          Fin 7 → ℝ) i := fun i ↦ by
      simp_rw [hP_entry]
      fin_cases i <;> simp [Fin.sum_univ_two, hW₂_entry] <;> norm_num
    refine le_antisymm (h1norm_le _ (by norm_num) fun i ↦ ?_) ?_
    · rw [hcol i]; fin_cases i <;> norm_num
    · have h3 := col_abs_sum_le_matrixOneNorm ((W₂ᵀ * W₂)⁻¹ * W₂ᵀ) 3
      rw [hcol 3] at h3; exact h3
  have hW₁_norm : matrixOneNorm (W₁ * R₁⁻¹ * Qᵀ) = 7 := by
    rw [Matrix.mul_assoc, hR₁inv_QT, Matrix.mul_one]
    refine le_antisymm (h1norm_le _ (by norm_num) fun j ↦ ?_) ?_
    · fin_cases j; simp [hW₁_entry]
    · simpa [hW₁_entry] using col_abs_sum_le_matrixOneNorm W₁ 0
  have hQT_norm : matrixOneNorm Qᵀ = 1 := by
    refine le_antisymm (h1norm_le _ (by norm_num) fun j ↦ ?_) ?_
    · fin_cases j; simp [hQ_abs]
    · simpa [hQ_abs] using col_abs_sum_le_matrixOneNorm Qᵀ 0
  have hR₁inv_norm : matrixOneNorm R₁⁻¹ = 1 := by
    rw [hR₁_inv]
    refine le_antisymm (h1norm_le _ (by norm_num) fun j ↦ ?_) ?_
    · fin_cases j; simp [hQ_abs]
    · simpa [hQ_abs] using col_abs_sum_le_matrixOneNorm Q 0
  have hR₂_norm : matrixOneNorm R₂ = 0 := by
    rw [hR₂_zero]
    exact le_antisymm (h1norm_le _ le_rfl fun _ ↦ by simp) (matrixOneNorm_nonneg _)
  have hsum_eq : ζ₁ + η₁ = 8287 / 1687 := by
    dsimp only [ζ₁, η₁]
    rw [hR₁inv_norm, hQT_norm, hR₂_norm, hP_norm, hW₁_norm,
      show paduaDim 1 = 3 by decide]
    norm_num
  -- Continuous clamp test function g(x) = min 1 (max (-1) (20 * max (x 0 - 3/4) (x 1 - 3/4)))
  let g : Vec2 → ℝ := fun x ↦ min 1 (max (-1) (20 * max (x 0 - 3 / 4) (x 1 - 3 / 4)))
  have hg_cont : Continuous g :=
    continuous_const.min (continuous_const.max (continuous_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.sub continuous_const).max
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.sub continuous_const))))
  have hg_abs : ∀ x : Vec2, |g x| ≤ 1 := fun x ↦ by
    dsimp only [g]
    rw [abs_le]
    exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have havg_const : ∀ (s : Tri2) (c : ℝ),
      (∀ x ∈ s.closedInterior, g x = c) → triangleAvg s g = c := fun s c hc ↦ by
    rw [triangleAvg_def,
      setIntegral_congr_fun (FiniteElement.isClosed_closedInterior s).measurableSet
        fun x hx ↦ hc x hx,
      ← triangleAvg_def, triangleAvg_const]
  have hg_avg : ∀ i : Fin 7,
      triangleAvg (literalBoundCounterTri i) g = if i.1 = 0 then -1 else 1 := fun i ↦ by
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Fin.val_zero, ↓reduceIte]
      refine havg_const _ (-1) fun x hx ↦ ?_
      have hb := literalBoundCounterTri_mem_box 0 hx
      have hb' : -1 ≤ x 0 ∧ x 0 ≤ 1 / 2 ∧ -1 ≤ x 1 ∧ x 1 ≤ 7 / 10 := by
        simpa only [litCounterBox, Fin.val_zero] using hb
      have hm : max (x 0 - 3 / 4) (x 1 - 3 / 4) ≤ -1 / 20 :=
        max_le (by linarith [hb'.2.1]) (by linarith [hb'.2.2.2])
      have h20 : 20 * max (x 0 - 3 / 4) (x 1 - 3 / 4) ≤ -1 := by linarith
      dsimp only [g]
      rw [max_eq_left h20, min_eq_right (by norm_num)]
    · have hi0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      simp only [hi0', ↓reduceIte]
      refine havg_const _ 1 fun x hx ↦ ?_
      have hb := literalBoundCounterTri_mem_box i hx
      have hm : (1 / 20 : ℝ) ≤ max (x 0 - 3 / 4) (x 1 - 3 / 4) := by
        fin_cases i
        · exact absurd rfl hi0
        · have hb' : 4 / 5 ≤ x 0 ∧ x 0 ≤ 13 / 15 ∧ -1 / 10 ≤ x 1 ∧ x 1 ≤ 1 / 10 := by
            simpa only [litCounterBox] using hb
          exact le_trans (by linarith [hb'.1] : (1 / 20 : ℝ) ≤ x 0 - 3 / 4) (le_max_left _ _)
        · have hb' : 13 / 15 ≤ x 0 ∧ x 0 ≤ 14 / 15 ∧ -1 / 10 ≤ x 1 ∧ x 1 ≤ 1 / 10 := by
            simpa only [litCounterBox] using hb
          exact le_trans (by linarith [hb'.1] : (1 / 20 : ℝ) ≤ x 0 - 3 / 4) (le_max_left _ _)
        · have hb' : 14 / 15 ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 / 10 ≤ x 1 ∧ x 1 ≤ 1 / 10 := by
            simpa only [litCounterBox] using hb
          exact le_trans (by linarith [hb'.1] : (1 / 20 : ℝ) ≤ x 0 - 3 / 4) (le_max_left _ _)
        · have hb' : -1 / 10 ≤ x 0 ∧ x 0 ≤ 1 / 10 ∧ 4 / 5 ≤ x 1 ∧ x 1 ≤ 13 / 15 := by
            simpa only [litCounterBox] using hb
          exact le_trans (by linarith [hb'.2.2.1] : (1 / 20 : ℝ) ≤ x 1 - 3 / 4) (le_max_right _ _)
        · have hb' : -1 / 10 ≤ x 0 ∧ x 0 ≤ 1 / 10 ∧ 13 / 15 ≤ x 1 ∧ x 1 ≤ 14 / 15 := by
            simpa only [litCounterBox] using hb
          exact le_trans (by linarith [hb'.2.2.1] : (1 / 20 : ℝ) ≤ x 1 - 3 / 4) (le_max_right _ _)
        · have hb' : -1 / 10 ≤ x 0 ∧ x 0 ≤ 1 / 10 ∧ 14 / 15 ≤ x 1 ∧ x 1 ≤ 1 := by
            simpa only [litCounterBox] using hb
          exact le_trans (by linarith [hb'.2.2.1] : (1 / 20 : ℝ) ≤ x 1 - 3 / 4) (le_max_right _ _)
      have h20 : (1 : ℝ) ≤ 20 * max (x 0 - 3 / 4) (x 1 - 3 / 4) := by linarith
      dsimp only [g]
      rw [max_eq_right (by linarith), min_eq_left h20]
  have hop_ge : ∀ (Ω : Set Vec2) [CompactSpace Ω]
      (ht_sub : ∀ i : Fin 7, (t i).closedInterior ⊆ Ω)
      (hcorner : vec2 (-1) (-1) ∈ Ω),
      (9067 / 1687 : ℝ) ≤ ‖histopolationRegressionCLM B t tSub ht_sub‖ := by
    intro Ω _ ht_sub hcorner
    let fΩ : C(Ω, ℝ) := ⟨fun x ↦ g x.1, hg_cont.comp continuous_subtype_val⟩
    have hfΩ_norm : ‖fΩ‖ ≤ 1 :=
      (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ hg_abs x.1
    let b : Fin 7 → ℝ := fun i ↦ triangleAvgLinearMap (t i) (ht_sub i) fΩ
    let dvec : Fin 1 → ℝ := fun k ↦ triangleAvgLinearMap (t (tSub k)) (ht_sub (tSub k)) fΩ
    have hb_eq : ∀ i : Fin 7, b i = if i.1 = 0 then -1 else 1 := fun i ↦ by
      dsimp only [b]
      rw [triangleAvgLinearMap_eq_of_eqOn (t i) (ht_sub i) fΩ (g := g) fun _ _ ↦ rfl]
      exact hg_avg i
    have hd_eq : dvec 0 = -1 := hb_eq 0
    let a₀ : Fin (paduaDim 1) → ℝ := fun j ↦ if j.1 = 0 then -1 else 3690 / 1687
    have ha₀ : a₀ j₀ = -1 ∧ a₀ j₁ = 3690 / 1687 ∧ a₀ j₂ = 3690 / 1687 := by
      simp [a₀, j₀, j₁, j₂]
    let z₀ : Fin 1 → ℝ := ![144 / 1687]
    have hz₀ : z₀ 0 = 144 / 1687 := rfl
    have hCa : C *ᵥ a₀ = dvec := by
      ext k; fin_cases k
      simp [Matrix.mulVec, dotProduct, hsum3, hC_entry, hj_val.1, hj_val.2.1, hj_val.2.2,
        ha₀.1, hd_eq]
    have hWa : W *ᵥ a₀ = fun i : Fin 7 ↦
        -1 + (3690 / 1687 : ℝ) * ((![0, 0, 0, 0, 38 / 45, 41 / 45, 44 / 45] : Fin 7 → ℝ) i +
          (![0, 38 / 45, 41 / 45, 44 / 45, 0, 0, 0] : Fin 7 → ℝ) i) := funext fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, hsum3, hW_entry, hj_val.1, hj_val.2.1, hj_val.2.2,
        ha₀.1, ha₀.2.1, ha₀.2.2]
      fin_cases i <;> simp <;> ring
    have hstat : (2 • (Wᵀ * W)) *ᵥ a₀ + Cᵀ *ᵥ z₀ = 2 • (Wᵀ *ᵥ b) := by
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hWa]
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_seven,
        Fin.sum_univ_one, Matrix.transpose_apply, hW_entry, hC_entry, hb_eq, hz₀]
      fin_cases j <;> simp <;> norm_num
    have ha_val : kktCoeff W C b dvec = a₀ :=
      (eq_kktCoeff_of_kkt_eq hW_inj hC_surj b dvec hstat hCa).1.symm
    have hpt_val :
        |histopolationRegressionCLM B t tSub ht_sub fΩ (⟨vec2 (-1) (-1), hcorner⟩ : Ω)| =
          9067 / 1687 := by
      rw [histopolationRegressionCLM_apply, histopolationRegressionPolyOp_def, Submodule.coe_sum,
        evalVec2_eq_leval, map_sum, hsum3]
      simp only [Submodule.coe_smul, map_smul, smul_eq_mul, ← evalVec2_eq_leval]
      change |kktCoeff W C b dvec j₀ * evalVec2 (B j₀).1 (vec2 (-1) (-1)) +
          kktCoeff W C b dvec j₁ * evalVec2 (B j₁).1 (vec2 (-1) (-1)) +
          kktCoeff W C b dvec j₂ * evalVec2 (B j₂).1 (vec2 (-1) (-1))| = _
      rw [ha_val, ha₀.1, ha₀.2.1, ha₀.2.2, evalVec2_cheb2DBasis_one, evalVec2_cheb2DBasis_one,
        evalVec2_cheb2DBasis_one, hj_val.1, hj_val.2.1, hj_val.2.2]
      simp; norm_num
    have hle1 : (9067 / 1687 : ℝ) ≤ ‖histopolationRegressionCLM B t tSub ht_sub fΩ‖ := by
      rw [← hpt_val, ← Real.norm_eq_abs]
      exact ContinuousMap.norm_coe_le_norm _ (⟨vec2 (-1) (-1), hcorner⟩ : Ω)
    have hle2 := ContinuousLinearMap.le_opNorm (histopolationRegressionCLM B t tSub ht_sub) fΩ
    have hle3 : ‖histopolationRegressionCLM B t tSub ht_sub‖ * ‖fΩ‖ ≤
        ‖histopolationRegressionCLM B t tSub ht_sub‖ * 1 :=
      mul_le_mul_of_nonneg_left hfΩ_norm (norm_nonneg _)
    linarith
  refine ⟨hsum_eq, hop_ge paduaSquare literalBoundCounterTriangulation_subset_paduaSquare
    (by simp [mem_paduaSquare_iff]), hop_ge literalBoundCounterDomain
      literalBoundCounterTriangulation.closedInterior_subset ?_⟩
  exact Set.mem_iUnion.mpr ⟨0, by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact subset_convexHull ℝ _ ⟨0, rfl⟩⟩

end Papers.arxiv_2506_03025
end
