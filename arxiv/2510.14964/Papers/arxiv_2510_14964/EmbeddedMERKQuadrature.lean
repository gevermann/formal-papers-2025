module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Reynolds, Sylvia Amihere, Dashon
   Mitchell, Vu Thai Luan, "Efficient and Flexible Multirate Temporal Adaptivity",
   arXiv:2510.14964v2, https://arxiv.org/abs/2510.14964v2. Original paper copyright (c) 2025-2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14964.EmbeddedMERK
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Embedded MERK Quadrature Orders and Exact Pure-Slow Steps

Formalization of polynomial quadrature orders (`MERK21`, `MERK32`, `MERK43`, `MERK54`), sharp
degree-plus-one failure proofs, and exact pure-slow polynomial step instantiations in
`ExplicitMRIMethod.IsExactMRIStep` for Appendix A of *Efficient and Flexible Multirate Temporal
Adaptivity* (`arXiv:2510.14964v2`, Daniel R. Reynolds, Sylvia Amihere, Dashon Mitchell, and Vu Thai
Luan), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_14964.HasMRIMainQuadratureOrder`,
  `Papers.arxiv_2510_14964.HasMRIEmbedQuadratureOrder`,
  `Papers.arxiv_2510_14964.hasMRIMainQuadratureOrder_iff_monomials`,
  `Papers.arxiv_2510_14964.hasMRIEmbedQuadratureOrder_iff_monomials`:
  unit-interval quadrature order predicates and monomial characterizations.
- `Papers.arxiv_2510_14964.merk21Method_quadrature_eq` ..
  `Papers.arxiv_2510_14964.merk54Method_quadrature_eq`,
  `Papers.arxiv_2510_14964.merk21Method_mainQuadrature_order_and_sharp` ..
  `Papers.arxiv_2510_14964.merk54Method_embedQuadrature_order_and_sharp`:
  closed-form unit-interval quadrature rules, exact polynomial quadrature orders, and sharp
  degree-plus-one failure proofs (`(1, 0)` for `MERK21`, `(2, 1)` for `MERK32`, `(3, 2)` for
  `MERK43`, and superconvergent `(4, 3)` for `MERK54`, corresponding to ODE orders `(2, 1)`,
  `(3, 2)`, `(4, 3)`, and `(5, 4)`).
- `Papers.arxiv_2510_14964.polyScaledAntideriv`,
  `Papers.arxiv_2510_14964.ExplicitMRIMethod.isExactMRIStep_poly_main`,
  `Papers.arxiv_2510_14964.ExplicitMRIMethod.isExactMRIStep_poly`,
  `Papers.arxiv_2510_14964.merk21Method_isExactMRIStep_poly` ..
  `Papers.arxiv_2510_14964.merk54Method_isExactMRIStep_poly`,
  `Papers.arxiv_2510_14964.merk54Method_isExactMRIStep_X_pow_four_witness`:
  exact pure-slow polynomial step realizations and concrete degree-4 `MERK54` witness.

## Source correspondence

- Appendix A (`main.tex`, lines 812-864):
  quadrature order verification and `ExplicitMRIMethod.IsExactMRIStep` instantiations for
  `MERK21`, `MERK32`, `MERK43`, and `MERK54`.
-/

@[expose] public section

namespace Papers.arxiv_2510_14964

/-! ### Exact Polynomial Quadrature Orders and Sharpness -/

section QuadratureOrders

/-- An explicit MRI method has main polynomial quadrature order `d` if its primary last-stage
forcing integrates every polynomial of degree at most `d` over `[0, 1]` exactly. -/
def HasMRIMainQuadratureOrder {s K : ℕ} [NeZero s]
    (M : ExplicitMRIMethod s K) (d : ℕ) : Prop :=
  ∀ p : Polynomial ℝ, p.natDegree ≤ d →
    (∫ θ in (0 : ℝ)..1,
      M.stageForcing (fun t _ ↦ p.eval t) 0 1 0 (ExplicitMRIMethod.lastStage s) θ) =
      ∫ θ in (0 : ℝ)..1, p.eval θ

/-- Definitional equality unfolding `HasMRIMainQuadratureOrder`. -/
lemma hasMRIMainQuadratureOrder_def {s K : ℕ} [NeZero s] (M : ExplicitMRIMethod s K) (d : ℕ) :
    HasMRIMainQuadratureOrder M d = (∀ p : Polynomial ℝ, p.natDegree ≤ d →
      (∫ θ in (0 : ℝ)..1,
        M.stageForcing (fun t _ ↦ p.eval t) 0 1 0 (ExplicitMRIMethod.lastStage s) θ) =
        ∫ θ in (0 : ℝ)..1, p.eval θ) := rfl

/-- Characterization of `HasMRIMainQuadratureOrder`. -/
@[simp, grind =] lemma hasMRIMainQuadratureOrder_iff {s K : ℕ} [NeZero s]
    {M : ExplicitMRIMethod s K} {d : ℕ} :
    HasMRIMainQuadratureOrder M d ↔ ∀ p : Polynomial ℝ, p.natDegree ≤ d →
      (∫ θ in (0 : ℝ)..1,
        M.stageForcing (fun t _ ↦ p.eval t) 0 1 0 (ExplicitMRIMethod.lastStage s) θ) =
        ∫ θ in (0 : ℝ)..1, p.eval θ := Iff.rfl

/-- An explicit MRI method has embedded polynomial quadrature order `d` if its embedded forcing
integrates every polynomial of degree at most `d` over `[0, 1]` exactly. -/
def HasMRIEmbedQuadratureOrder {s K : ℕ} (M : ExplicitMRIMethod s K) (d : ℕ) : Prop :=
  ∀ p : Polynomial ℝ, p.natDegree ≤ d →
    (∫ θ in (0 : ℝ)..1, M.embedForcing (fun t _ ↦ p.eval t) 0 1 0 θ) =
      ∫ θ in (0 : ℝ)..1, p.eval θ

/-- Definitional equality unfolding `HasMRIEmbedQuadratureOrder`. -/
lemma hasMRIEmbedQuadratureOrder_def {s K : ℕ} (M : ExplicitMRIMethod s K) (d : ℕ) :
    HasMRIEmbedQuadratureOrder M d = (∀ p : Polynomial ℝ, p.natDegree ≤ d →
      (∫ θ in (0 : ℝ)..1, M.embedForcing (fun t _ ↦ p.eval t) 0 1 0 θ) =
        ∫ θ in (0 : ℝ)..1, p.eval θ) := rfl

/-- Characterization of `HasMRIEmbedQuadratureOrder`. -/
@[simp, grind =] lemma hasMRIEmbedQuadratureOrder_iff {s K : ℕ}
    {M : ExplicitMRIMethod s K} {d : ℕ} :
    HasMRIEmbedQuadratureOrder M d ↔ ∀ p : Polynomial ℝ, p.natDegree ≤ d →
      (∫ θ in (0 : ℝ)..1, M.embedForcing (fun t _ ↦ p.eval t) 0 1 0 θ) =
        ∫ θ in (0 : ℝ)..1, p.eval θ := Iff.rfl

private theorem integral_poly_eval_unit_of_lt (p : Polynomial ℝ) {n : ℕ} (hn : p.natDegree < n) :
    (∫ θ in (0 : ℝ)..1, p.eval θ) = ∑ m ∈ Finset.range n, p.coeff m / ((m : ℝ) + 1) := by
  have heq : (fun θ : ℝ ↦ p.eval θ) = fun θ ↦ ∑ m ∈ Finset.range n, p.coeff m * θ ^ m :=
    funext fun θ ↦ Polynomial.eval_eq_sum_range' hn θ
  rw [heq, intervalIntegral.integral_finsetSum fun m _ ↦ Continuous.intervalIntegrable
    (by fun_prop) 0 1]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp [div_eq_mul_inv]

/-- Closed-form unit-interval integral of any polynomial `p : Polynomial ℝ`. -/
theorem integral_poly_eval_unit (p : Polynomial ℝ) :
    (∫ θ in (0 : ℝ)..1, p.eval θ) =
      ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m / ((m : ℝ) + 1) :=
  integral_poly_eval_unit_of_lt p (Nat.lt_succ_self _)

private theorem integral_quad_combo_unit {s K : ℕ} (c : Fin s → ℝ) (w : Fin s → Fin K → ℝ)
    (p : Polynomial ℝ) :
    (∫ θ in (0 : ℝ)..1, ∑ j : Fin s, ∑ k : Fin K, (w j k * θ ^ k.1) * p.eval (c j)) =
      ∑ j : Fin s, (∑ k : Fin K, w j k / ((k.1 : ℝ) + 1)) * p.eval (c j) := by
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ Continuous.intervalIntegrable
    (by fun_prop) 0 1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ Continuous.intervalIntegrable
    (by fun_prop) 0 1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heq : (fun θ : ℝ ↦ (w j k * θ ^ k.1) * p.eval (c j)) =
      fun θ ↦ (w j k * p.eval (c j)) * θ ^ k.1 := funext fun θ ↦ by ring
  rw [heq, intervalIntegral.integral_const_mul, integral_pow]
  simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

/-- Closed-form quadrature sum for `stageForcing` on `[0, 1]` with `t_n = 0, H = 1`. -/
theorem ExplicitMRIMethod.integral_stageForcing_poly_unit {s K : ℕ} (M : ExplicitMRIMethod s K)
    (p : Polynomial ℝ) (i : Fin s) :
    (∫ θ in (0 : ℝ)..1, M.stageForcing (fun t _ ↦ p.eval t) 0 1 0 i θ) =
      ∑ j : Fin s, (∑ k : Fin K, M.gamma i j k / ((k.1 : ℝ) + 1)) * p.eval (M.stageEnd j) := by
  have heq : (fun θ : ℝ ↦ M.stageForcing (fun t _ ↦ p.eval t) 0 1 0 i θ) =
      fun θ ↦ ∑ j : Fin s, ∑ k : Fin K, (M.gamma i j k * θ ^ k.1) * p.eval (M.stageEnd j) := by
    ext θ; simp [ExplicitMRIMethod.stageForcing_apply]
  rw [heq]; exact integral_quad_combo_unit M.stageEnd (M.gamma i) p

/-- Closed-form quadrature sum for `embedForcing` on `[0, 1]` with `t_n = 0, H = 1`. -/
theorem ExplicitMRIMethod.integral_embedForcing_poly_unit {s K : ℕ} (M : ExplicitMRIMethod s K)
    (p : Polynomial ℝ) :
    (∫ θ in (0 : ℝ)..1, M.embedForcing (fun t _ ↦ p.eval t) 0 1 0 θ) =
      ∑ j : Fin s, (∑ k : Fin K, M.embedGamma j k / ((k.1 : ℝ) + 1)) * p.eval (M.stageEnd j) := by
  have heq : (fun θ : ℝ ↦ M.embedForcing (fun t _ ↦ p.eval t) 0 1 0 θ) =
      fun θ ↦ ∑ j : Fin s, ∑ k : Fin K, (M.embedGamma j k * θ ^ k.1) * p.eval (M.stageEnd j) := by
    ext θ; simp [ExplicitMRIMethod.embedForcing_apply]
  rw [heq]; exact integral_quad_combo_unit M.stageEnd M.embedGamma p

private theorem quadOrder_iff_monomials_aux {s : ℕ} (c weights : Fin s → ℝ) (d : ℕ) :
    (∀ p : Polynomial ℝ, p.natDegree ≤ d →
      (∑ j : Fin s, weights j * p.eval (c j)) = ∫ θ in (0 : ℝ)..1, p.eval θ) ↔
      ∀ m : ℕ, m ≤ d → (∑ j : Fin s, weights j * c j ^ m) = 1 / ((m : ℝ) + 1) := by
  refine ⟨fun h m hm ↦ ?_, fun hm p hp ↦ ?_⟩
  · have hdeg : (Polynomial.X ^ m : Polynomial ℝ).natDegree ≤ d := by
      simpa [Polynomial.natDegree_X_pow] using hm
    simpa [integral_pow] using h (Polynomial.X ^ m) hdeg
  · have hlt : p.natDegree < d + 1 := Nat.lt_succ_of_le hp
    rw [integral_poly_eval_unit_of_lt p hlt]
    calc
      ∑ j : Fin s, weights j * p.eval (c j)
          = ∑ j : Fin s, weights j * ∑ m ∈ Finset.range (d + 1), p.coeff m * c j ^ m :=
            Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.eval_eq_sum_range' hlt]
      _ = ∑ m ∈ Finset.range (d + 1), p.coeff m * ∑ j : Fin s, weights j * c j ^ m := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ m ∈ Finset.range (d + 1), p.coeff m / ((m : ℝ) + 1) :=
            Finset.sum_congr rfl fun m hm_mem ↦ by
              rw [hm m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)), mul_one_div]

/-- Monomial criterion for `HasMRIMainQuadratureOrder`. -/
theorem hasMRIMainQuadratureOrder_iff_monomials {s K : ℕ} [NeZero s]
    (M : ExplicitMRIMethod s K) (d : ℕ) :
    HasMRIMainQuadratureOrder M d ↔ ∀ m : ℕ, m ≤ d →
      (∑ j : Fin s, (∑ k : Fin K, M.gamma (ExplicitMRIMethod.lastStage s) j k / ((k.1 : ℝ) + 1)) *
        M.stageEnd j ^ m) = 1 / ((m : ℝ) + 1) := by
  simp only [hasMRIMainQuadratureOrder_iff, M.integral_stageForcing_poly_unit]
  exact quadOrder_iff_monomials_aux M.stageEnd _ d

/-- Monomial criterion for `HasMRIEmbedQuadratureOrder`. -/
theorem hasMRIEmbedQuadratureOrder_iff_monomials {s K : ℕ} (M : ExplicitMRIMethod s K) (d : ℕ) :
    HasMRIEmbedQuadratureOrder M d ↔ ∀ m : ℕ, m ≤ d →
      (∑ j : Fin s, (∑ k : Fin K, M.embedGamma j k / ((k.1 : ℝ) + 1)) *
        M.stageEnd j ^ m) = 1 / ((m : ℝ) + 1) := by
  simp only [hasMRIEmbedQuadratureOrder_iff, M.integral_embedForcing_poly_unit]
  exact quadOrder_iff_monomials_aux M.stageEnd _ d

/-- Closed-form quadrature identities for `merk21Method` (`main` midpoint rule, `embed` Euler). -/
theorem merk21Method_quadrature_eq (p : Polynomial ℝ) :
    (∫ θ in (0 : ℝ)..1,
      merk21Method.stageForcing (fun t _ ↦ p.eval t) 0 1 0 (ExplicitMRIMethod.lastStage 3) θ) =
        p.eval (1 / 2) ∧
      (∫ θ in (0 : ℝ)..1, merk21Method.embedForcing (fun t _ ↦ p.eval t) 0 1 0 θ) = p.eval 0 := by
  rw [merk21Method.integral_stageForcing_poly_unit, merk21Method.integral_embedForcing_poly_unit]
  have hq := merk21Method_quadrature_sums (fun j ↦ p.eval (merk21Method.stageEnd j))
  rw [show ExplicitMRIMethod.lastStage 3 = 2 from rfl, hq.1, hq.2,
    merk_stageEnd_eval.1 1, merk_stageEnd_eval.1 0]
  norm_num

/-- Closed-form quadrature identities for `merk32Method`. -/
theorem merk32Method_quadrature_eq (p : Polynomial ℝ) :
    (∫ θ in (0 : ℝ)..1,
      merk32Method.stageForcing (fun t _ ↦ p.eval t) 0 1 0 (ExplicitMRIMethod.lastStage 4) θ) =
        (1 / 4 : ℝ) * p.eval 0 + (3 / 4 : ℝ) * p.eval (2 / 3) ∧
      (∫ θ in (0 : ℝ)..1, merk32Method.embedForcing (fun t _ ↦ p.eval t) 0 1 0 θ) =
        p.eval (1 / 2) := by
  rw [merk32Method.integral_stageForcing_poly_unit, merk32Method.integral_embedForcing_poly_unit]
  have hq := merk32Method_quadrature_sums (fun j ↦ p.eval (merk32Method.stageEnd j))
  rw [show ExplicitMRIMethod.lastStage 4 = 3 from rfl, hq.1, hq.2,
    merk_stageEnd_eval.2.1 0, merk_stageEnd_eval.2.1 2, merk_stageEnd_eval.2.1 1]
  norm_num

/-- Closed-form quadrature identities for `merk43Method`. -/
theorem merk43Method_quadrature_eq (p : Polynomial ℝ) :
    (∫ θ in (0 : ℝ)..1,
      merk43Method.stageForcing (fun t _ ↦ p.eval t) 0 1 0 (ExplicitMRIMethod.lastStage 7) θ) =
        (1 / 10 : ℝ) * p.eval 0 + (2 / 5 : ℝ) * p.eval (5 / 6) + (1 / 2 : ℝ) * p.eval (1 / 3) ∧
      (∫ θ in (0 : ℝ)..1, merk43Method.embedForcing (fun t _ ↦ p.eval t) 0 1 0 θ) =
        (1 / 2 : ℝ) * p.eval 0 + 2 * p.eval (1 / 2) - (3 / 2 : ℝ) * p.eval (1 / 3) := by
  rw [merk43Method.integral_stageForcing_poly_unit, merk43Method.integral_embedForcing_poly_unit]
  have hq := merk43Method_quadrature_sums (fun j ↦ p.eval (merk43Method.stageEnd j))
  rw [show ExplicitMRIMethod.lastStage 7 = 6 from rfl, hq.1, hq.2,
    merk_stageEnd_eval.2.2.1 0, merk_stageEnd_eval.2.2.1 4, merk_stageEnd_eval.2.2.1 5,
    merk_stageEnd_eval.2.2.1 2, merk_stageEnd_eval.2.2.1 3]
  norm_num

private lemma sum_div_swap {s K : ℕ} (w : Fin s → Fin K → ℝ) (f : Fin s → ℝ) :
    (∑ j : Fin s, (∑ k : Fin K, w j k / ((k.1 : ℝ) + 1)) * f j) =
      ∑ k : Fin K, (∑ j : Fin s, w j k * f j) / ((k.1 : ℝ) + 1) := by
  simp_rw [Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Closed-form quadrature identities for `merk54Method`. -/
theorem merk54Method_quadrature_eq (p : Polynomial ℝ) :
    (∫ θ in (0 : ℝ)..1,
      merk54Method.stageForcing (fun t _ ↦ p.eval t) 0 1 0 (ExplicitMRIMethod.lastStage 11) θ) =
        (11 / 84 : ℝ) * p.eval 0 + (125 / 21 : ℝ) * p.eval (7 / 10) +
          (5 / 3 : ℝ) * p.eval (1 / 2) - (27 / 4 : ℝ) * p.eval (2 / 3) ∧
      (∫ θ in (0 : ℝ)..1, merk54Method.embedForcing (fun t _ ↦ p.eval t) 0 1 0 θ) =
        -(5 / 6 : ℝ) * p.eval 0 + (14 / 3 : ℝ) * p.eval (1 / 2) -
          (27 / 2 : ℝ) * p.eval (1 / 3) + (32 / 3 : ℝ) * p.eval (1 / 4) := by
  have hemb : (fun θ : ℝ ↦ merk54Method.embedForcing (fun t _ ↦ p.eval t) 0 1 0 θ) =
      fun θ ↦ merk54Method.stageForcing (fun t _ ↦ p.eval t) 0 1 0 7 θ :=
    funext fun θ ↦ merk54Method_embedForcing_eq_stageForcing_seven _ _ _ _ _
  rw [hemb, merk54Method.integral_stageForcing_poly_unit,
    merk54Method.integral_stageForcing_poly_unit]
  rw [show ExplicitMRIMethod.lastStage 11 = 10 from rfl, sum_div_swap, sum_div_swap]
  have hs : ∀ k : Fin 4, _ := merk54Method_stage_sums (fun j ↦ p.eval (merk54Method.stageEnd j))
  constructor
  · simp_rw [fun k ↦ (hs k).1, Fin.sum_univ_four, merk_stageEnd_eval.2.2.2, merk54Node_apply]
    norm_num; ring
  · simp_rw [fun k ↦ (hs k).2, Fin.sum_univ_four, merk_stageEnd_eval.2.2.2, merk54Node_apply]
    norm_num; ring

private lemma not_mainQuad_of_pow {s K : ℕ} [NeZero s] {M : ExplicitMRIMethod s K} {n : ℕ}
    {val1 val2 : ℝ} (hne : val1 ≠ val2)
    (h1 : (∫ θ in (0 : ℝ)..1,
      M.stageForcing (fun t _ ↦ (Polynomial.X ^ n).eval t) 0 1 0
        (ExplicitMRIMethod.lastStage s) θ) = val1)
    (h2 : (∫ θ in (0 : ℝ)..1, (Polynomial.X ^ n : Polynomial ℝ).eval θ) = val2) :
    ¬ HasMRIMainQuadratureOrder M n := fun h ↦ by
  have hbad := h (Polynomial.X ^ n) (by rw [Polynomial.natDegree_X_pow])
  rw [h1, h2] at hbad; exact hne hbad

private lemma not_embedQuad_of_pow {s K : ℕ} {M : ExplicitMRIMethod s K} {n : ℕ}
    {val1 val2 : ℝ} (hne : val1 ≠ val2)
    (h1 : (∫ θ in (0 : ℝ)..1,
      M.embedForcing (fun t _ ↦ (Polynomial.X ^ n).eval t) 0 1 0 θ) = val1)
    (h2 : (∫ θ in (0 : ℝ)..1, (Polynomial.X ^ n : Polynomial ℝ).eval θ) = val2) :
    ¬ HasMRIEmbedQuadratureOrder M n := fun h ↦ by
  have hbad := h (Polynomial.X ^ n) (by rw [Polynomial.natDegree_X_pow])
  rw [h1, h2] at hbad; exact hne hbad

/-- `merk21Method` has main quadrature order `1` (`ODE` order `2`) and fails sharply at degree `2`
(`1 / 4 ≠ 1 / 3` on `X ^ 2`). -/
theorem merk21Method_mainQuadrature_order_and_sharp :
    HasMRIMainQuadratureOrder merk21Method 1 ∧
      (∫ θ in (0 : ℝ)..1,
        merk21Method.stageForcing (fun t _ ↦ (Polynomial.X ^ 2).eval t) 0 1 0
          (ExplicitMRIMethod.lastStage 3) θ) = 1 / 4 ∧
      (∫ θ in (0 : ℝ)..1, (Polynomial.X ^ 2 : Polynomial ℝ).eval θ) = 1 / 3 ∧
      ¬ HasMRIMainQuadratureOrder merk21Method 2 := by
  have hord : HasMRIMainQuadratureOrder merk21Method 1 := fun p hp ↦ by
    have hlt : p.natDegree < 2 := Nat.lt_succ_of_le hp
    rw [(merk21Method_quadrature_eq p).1, integral_poly_eval_unit_of_lt p hlt]
    simp only [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]; ring
  have hx2 : (∫ θ in (0 : ℝ)..1, merk21Method.stageForcing (fun t _ ↦ (Polynomial.X ^ 2).eval t)
      0 1 0 (ExplicitMRIMethod.lastStage 3) θ) = 1 / 4 := by
    rw [(merk21Method_quadrature_eq (Polynomial.X ^ 2)).1]; norm_num
  have hint : (∫ θ in (0 : ℝ)..1, (Polynomial.X ^ 2 : Polynomial ℝ).eval θ) = 1 / 3 := by
    simp [integral_pow]; norm_num
  exact ⟨hord, hx2, hint, not_mainQuad_of_pow (by norm_num) hx2 hint⟩

/-- `merk21Method` has embedded quadrature order `0` (`ODE` order `1`) and fails sharply at degree
`1` (`0 ≠ 1 / 2` on `X`). -/
theorem merk21Method_embedQuadrature_order_and_sharp :
    HasMRIEmbedQuadratureOrder merk21Method 0 ∧
      (∫ θ in (0 : ℝ)..1,
        merk21Method.embedForcing (fun t _ ↦ Polynomial.X.eval t) 0 1 0 θ) = 0 ∧
      (∫ θ in (0 : ℝ)..1, (Polynomial.X : Polynomial ℝ).eval θ) = 1 / 2 ∧
      ¬ HasMRIEmbedQuadratureOrder merk21Method 1 := by
  have hord : HasMRIEmbedQuadratureOrder merk21Method 0 := fun p hp ↦ by
    have hlt : p.natDegree < 1 := Nat.lt_succ_of_le hp
    rw [(merk21Method_quadrature_eq p).2, integral_poly_eval_unit_of_lt p hlt]
    simp only [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]; ring
  have hx1 : (∫ θ in (0 : ℝ)..1,
      merk21Method.embedForcing (fun t _ ↦ Polynomial.X.eval t) 0 1 0 θ) = 0 := by
    rw [(merk21Method_quadrature_eq Polynomial.X).2]; norm_num
  have hint : (∫ θ in (0 : ℝ)..1, (Polynomial.X : Polynomial ℝ).eval θ) = 1 / 2 := by
    simp [integral_id]
  refine ⟨hord, hx1, hint, fun h1 ↦ ?_⟩
  have hbad := h1 Polynomial.X (by simp [Polynomial.natDegree_X])
  rw [hx1, hint] at hbad; norm_num at hbad

/-- `merk32Method` has main quadrature order `2` (`ODE` order `3`) and fails sharply at degree `3`
(`2 / 9 ≠ 1 / 4` on `X ^ 3`). -/
theorem merk32Method_mainQuadrature_order_and_sharp :
    HasMRIMainQuadratureOrder merk32Method 2 ∧
      (∫ θ in (0 : ℝ)..1,
        merk32Method.stageForcing (fun t _ ↦ (Polynomial.X ^ 3).eval t) 0 1 0
          (ExplicitMRIMethod.lastStage 4) θ) = 2 / 9 ∧
      (∫ θ in (0 : ℝ)..1, (Polynomial.X ^ 3 : Polynomial ℝ).eval θ) = 1 / 4 ∧
      ¬ HasMRIMainQuadratureOrder merk32Method 3 := by
  have hord : HasMRIMainQuadratureOrder merk32Method 2 := fun p hp ↦ by
    have hlt : p.natDegree < 3 := Nat.lt_succ_of_le hp
    rw [(merk32Method_quadrature_eq p).1, integral_poly_eval_unit_of_lt p hlt]
    simp only [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]; ring
  have hx3 : (∫ θ in (0 : ℝ)..1, merk32Method.stageForcing (fun t _ ↦ (Polynomial.X ^ 3).eval t)
      0 1 0 (ExplicitMRIMethod.lastStage 4) θ) = 2 / 9 := by
    rw [(merk32Method_quadrature_eq (Polynomial.X ^ 3)).1]; norm_num
  have hint : (∫ θ in (0 : ℝ)..1, (Polynomial.X ^ 3 : Polynomial ℝ).eval θ) = 1 / 4 := by
    simp [integral_pow]; norm_num
  exact ⟨hord, hx3, hint, not_mainQuad_of_pow (by norm_num) hx3 hint⟩

/-- `merk32Method` has embedded quadrature order `1` (`ODE` order `2`) and fails sharply at degree
`2` (`1 / 4 ≠ 1 / 3` on `X ^ 2`). -/
theorem merk32Method_embedQuadrature_order_and_sharp :
    HasMRIEmbedQuadratureOrder merk32Method 1 ∧
      (∫ θ in (0 : ℝ)..1,
        merk32Method.embedForcing (fun t _ ↦ (Polynomial.X ^ 2).eval t) 0 1 0 θ) = 1 / 4 ∧
      (∫ θ in (0 : ℝ)..1, (Polynomial.X ^ 2 : Polynomial ℝ).eval θ) = 1 / 3 ∧
      ¬ HasMRIEmbedQuadratureOrder merk32Method 2 := by
  have hord : HasMRIEmbedQuadratureOrder merk32Method 1 := fun p hp ↦ by
    have hlt : p.natDegree < 2 := Nat.lt_succ_of_le hp
    rw [(merk32Method_quadrature_eq p).2, integral_poly_eval_unit_of_lt p hlt]
    simp only [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]; ring
  have hx2 : (∫ θ in (0 : ℝ)..1,
      merk32Method.embedForcing (fun t _ ↦ (Polynomial.X ^ 2).eval t) 0 1 0 θ) = 1 / 4 := by
    rw [(merk32Method_quadrature_eq (Polynomial.X ^ 2)).2]; norm_num
  have hint : (∫ θ in (0 : ℝ)..1, (Polynomial.X ^ 2 : Polynomial ℝ).eval θ) = 1 / 3 := by
    simp [integral_pow]; norm_num
  exact ⟨hord, hx2, hint, not_embedQuad_of_pow (by norm_num) hx2 hint⟩

/-- `merk43Method` has main quadrature order `3` (`ODE` order `4`) and fails sharply at degree `4`
(`43 / 216 ≠ 1 / 5` on `X ^ 4`). -/
theorem merk43Method_mainQuadrature_order_and_sharp :
    HasMRIMainQuadratureOrder merk43Method 3 ∧
      (∫ θ in (0 : ℝ)..1,
        merk43Method.stageForcing (fun t _ ↦ (Polynomial.X ^ 4).eval t) 0 1 0
          (ExplicitMRIMethod.lastStage 7) θ) = 43 / 216 ∧
      (∫ θ in (0 : ℝ)..1, (Polynomial.X ^ 4 : Polynomial ℝ).eval θ) = 1 / 5 ∧
      ¬ HasMRIMainQuadratureOrder merk43Method 4 := by
  have hord : HasMRIMainQuadratureOrder merk43Method 3 := fun p hp ↦ by
    have hlt : p.natDegree < 4 := Nat.lt_succ_of_le hp
    rw [(merk43Method_quadrature_eq p).1, integral_poly_eval_unit_of_lt p hlt]
    simp only [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]; ring
  have hx4 : (∫ θ in (0 : ℝ)..1, merk43Method.stageForcing (fun t _ ↦ (Polynomial.X ^ 4).eval t)
      0 1 0 (ExplicitMRIMethod.lastStage 7) θ) = 43 / 216 := by
    rw [(merk43Method_quadrature_eq (Polynomial.X ^ 4)).1]; norm_num
  have hint : (∫ θ in (0 : ℝ)..1, (Polynomial.X ^ 4 : Polynomial ℝ).eval θ) = 1 / 5 := by
    simp [integral_pow]; norm_num
  exact ⟨hord, hx4, hint, not_mainQuad_of_pow (by norm_num) hx4 hint⟩

/-- `merk43Method` has embedded quadrature order `2` (`ODE` order `3`) and fails sharply at degree
`3` (`7 / 36 ≠ 1 / 4` on `X ^ 3`). -/
theorem merk43Method_embedQuadrature_order_and_sharp :
    HasMRIEmbedQuadratureOrder merk43Method 2 ∧
      (∫ θ in (0 : ℝ)..1,
        merk43Method.embedForcing (fun t _ ↦ (Polynomial.X ^ 3).eval t) 0 1 0 θ) = 7 / 36 ∧
      (∫ θ in (0 : ℝ)..1, (Polynomial.X ^ 3 : Polynomial ℝ).eval θ) = 1 / 4 ∧
      ¬ HasMRIEmbedQuadratureOrder merk43Method 3 := by
  have hord : HasMRIEmbedQuadratureOrder merk43Method 2 := fun p hp ↦ by
    have hlt : p.natDegree < 3 := Nat.lt_succ_of_le hp
    rw [(merk43Method_quadrature_eq p).2, integral_poly_eval_unit_of_lt p hlt]
    simp only [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]; ring
  have hx3 : (∫ θ in (0 : ℝ)..1,
      merk43Method.embedForcing (fun t _ ↦ (Polynomial.X ^ 3).eval t) 0 1 0 θ) = 7 / 36 := by
    rw [(merk43Method_quadrature_eq (Polynomial.X ^ 3)).2]; norm_num
  have hint : (∫ θ in (0 : ℝ)..1, (Polynomial.X ^ 3 : Polynomial ℝ).eval θ) = 1 / 4 := by
    simp [integral_pow]; norm_num
  exact ⟨hord, hx3, hint, not_embedQuad_of_pow (by norm_num) hx3 hint⟩

/-- `merk54Method` achieves superconvergent main quadrature order `4` (`ODE` order `5`) and fails
sharply at degree `5` (`589 / 3600 ≠ 1 / 6` on `X ^ 5`). -/
theorem merk54Method_mainQuadrature_order_and_sharp :
    HasMRIMainQuadratureOrder merk54Method 4 ∧
      (∫ θ in (0 : ℝ)..1,
        merk54Method.stageForcing (fun t _ ↦ (Polynomial.X ^ 5).eval t) 0 1 0
          (ExplicitMRIMethod.lastStage 11) θ) = 589 / 3600 ∧
      (∫ θ in (0 : ℝ)..1, (Polynomial.X ^ 5 : Polynomial ℝ).eval θ) = 1 / 6 ∧
      ¬ HasMRIMainQuadratureOrder merk54Method 5 := by
  have hord : HasMRIMainQuadratureOrder merk54Method 4 := fun p hp ↦ by
    have hlt : p.natDegree < 5 := Nat.lt_succ_of_le hp
    rw [(merk54Method_quadrature_eq p).1, integral_poly_eval_unit_of_lt p hlt]
    simp only [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]; ring
  have hx5 : (∫ θ in (0 : ℝ)..1, merk54Method.stageForcing (fun t _ ↦ (Polynomial.X ^ 5).eval t)
      0 1 0 (ExplicitMRIMethod.lastStage 11) θ) = 589 / 3600 := by
    rw [(merk54Method_quadrature_eq (Polynomial.X ^ 5)).1]; norm_num
  have hint : (∫ θ in (0 : ℝ)..1, (Polynomial.X ^ 5 : Polynomial ℝ).eval θ) = 1 / 6 := by
    simp [integral_pow]; norm_num
  exact ⟨hord, hx5, hint, not_mainQuad_of_pow (by norm_num) hx5 hint⟩

/-- `merk54Method` has embedded quadrature order `3` (`ODE` order `4`) and fails sharply at degree
`4` (`1 / 6 ≠ 1 / 5` on `X ^ 4`). -/
theorem merk54Method_embedQuadrature_order_and_sharp :
    HasMRIEmbedQuadratureOrder merk54Method 3 ∧
      (∫ θ in (0 : ℝ)..1,
        merk54Method.embedForcing (fun t _ ↦ (Polynomial.X ^ 4).eval t) 0 1 0 θ) = 1 / 6 ∧
      (∫ θ in (0 : ℝ)..1, (Polynomial.X ^ 4 : Polynomial ℝ).eval θ) = 1 / 5 ∧
      ¬ HasMRIEmbedQuadratureOrder merk54Method 4 := by
  have hord : HasMRIEmbedQuadratureOrder merk54Method 3 := fun p hp ↦ by
    have hlt : p.natDegree < 4 := Nat.lt_succ_of_le hp
    rw [(merk54Method_quadrature_eq p).2, integral_poly_eval_unit_of_lt p hlt]
    simp only [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]; ring
  have hx4 : (∫ θ in (0 : ℝ)..1,
      merk54Method.embedForcing (fun t _ ↦ (Polynomial.X ^ 4).eval t) 0 1 0 θ) = 1 / 6 := by
    rw [(merk54Method_quadrature_eq (Polynomial.X ^ 4)).2]; norm_num
  have hint : (∫ θ in (0 : ℝ)..1, (Polynomial.X ^ 4 : Polynomial ℝ).eval θ) = 1 / 5 := by
    simp [integral_pow]; norm_num
  exact ⟨hord, hx4, hint, not_embedQuad_of_pow (by norm_num) hx4 hint⟩

end QuadratureOrders

/-! ### Exact Pure-Slow Polynomial Steps in `ExplicitMRIMethod.IsExactMRIStep` -/

section ExactPolynomialSteps

/-- Canonical antiderivative of `θ ↦ p.eval ((θ - t_n) / H)` anchored at `y(t_n) = y₀`. -/
noncomputable def polyScaledAntideriv (p : Polynomial ℝ) (t_n H y₀ θ : ℝ) : ℝ :=
  y₀ + H * ∑ m ∈ Finset.range (p.natDegree + 1),
    (p.coeff m / ((m : ℝ) + 1)) * ((θ - t_n) / H) ^ (m + 1)

/-- Definitional unfolding of `polyScaledAntideriv`. -/
lemma polyScaledAntideriv_def (p : Polynomial ℝ) (t_n H y₀ : ℝ) :
    polyScaledAntideriv p t_n H y₀ = fun θ ↦
      y₀ + H * ∑ m ∈ Finset.range (p.natDegree + 1),
        (p.coeff m / ((m : ℝ) + 1)) * ((θ - t_n) / H) ^ (m + 1) := rfl

/-- Evaluation formula for `polyScaledAntideriv`. -/
@[simp, grind =] lemma polyScaledAntideriv_apply (p : Polynomial ℝ) (t_n H y₀ θ : ℝ) :
    polyScaledAntideriv p t_n H y₀ θ =
      y₀ + H * ∑ m ∈ Finset.range (p.natDegree + 1),
        (p.coeff m / ((m : ℝ) + 1)) * ((θ - t_n) / H) ^ (m + 1) := rfl

/-- Initial value of `polyScaledAntideriv` at `t_n` is `y₀`. -/
@[grind =] theorem polyScaledAntideriv_at_t_n (p : Polynomial ℝ) (t_n H y₀ : ℝ) :
    polyScaledAntideriv p t_n H y₀ t_n = y₀ := by
  simp [polyScaledAntideriv_apply]

/-- Derivative of `polyScaledAntideriv` when `H ≠ 0`. -/
theorem hasDerivAt_polyScaledAntideriv (p : Polynomial ℝ) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0)
    (y₀ θ : ℝ) :
    HasDerivAt (polyScaledAntideriv p t_n H y₀) (p.eval ((θ - t_n) / H)) θ := by
  rw [polyScaledAntideriv_def]
  have hlin : HasDerivAt (fun x : ℝ ↦ (x - t_n) / H) (1 / H) θ := by
    simpa using ((hasDerivAt_id θ).sub_const t_n).div_const H
  have hterm : ∀ m ∈ Finset.range (p.natDegree + 1),
      HasDerivAt
        (fun x : ℝ ↦ (p.coeff m / ((m : ℝ) + 1)) * ((x - t_n) / H) ^ (m + 1))
        ((p.coeff m * ((θ - t_n) / H) ^ m) / H) θ := by
    intro m _
    have hpow := (hlin.pow (m + 1)).const_mul (p.coeff m / ((m : ℝ) + 1))
    convert hpow using 1
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hm1, hH]
  have hmul := ((HasDerivAt.fun_sum hterm).const_mul H).const_add y₀
  convert hmul using 1
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  field_simp [hH]

private noncomputable def coeffPolyAntideriv {s K : ℕ} (c : Fin s → ℝ) (w : Fin s → Fin K → ℝ)
    (a0 : ℝ) (p : Polynomial ℝ) (t_n H v₀ θ : ℝ) : ℝ :=
  v₀ + H * ∑ k : Fin K,
    ((∑ j : Fin s, w j k * p.eval (c j)) / ((k.1 : ℝ) + 1)) *
      (((θ - t_n) / H) ^ (k.1 + 1) - a0 ^ (k.1 + 1))

private lemma coeffPolyAntideriv_start {s K : ℕ} (c : Fin s → ℝ) (w : Fin s → Fin K → ℝ)
    (a0 : ℝ) (p : Polynomial ℝ) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0) (v₀ : ℝ) :
    coeffPolyAntideriv c w a0 p t_n H v₀ (t_n + a0 * H) = v₀ := by
  simp [coeffPolyAntideriv, mul_div_cancel_right₀ _ hH]

private lemma hasDerivAt_coeffPolyAntideriv {s K : ℕ} (c : Fin s → ℝ) (w : Fin s → Fin K → ℝ)
    (a0 : ℝ) (p : Polynomial ℝ) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0) (v₀ θ : ℝ) :
    HasDerivAt (coeffPolyAntideriv c w a0 p t_n H v₀)
      (∑ j : Fin s, ∑ k : Fin K,
        (w j k * ((θ - t_n) / H) ^ k.1) * p.eval (c j)) θ := by
  change HasDerivAt (fun x ↦ v₀ + H * ∑ k : Fin K,
    ((∑ j : Fin s, w j k * p.eval (c j)) / ((k.1 : ℝ) + 1)) *
      (((x - t_n) / H) ^ (k.1 + 1) - a0 ^ (k.1 + 1))) _ θ
  have hlin : HasDerivAt (fun x : ℝ ↦ (x - t_n) / H) (1 / H) θ := by
    simpa using ((hasDerivAt_id θ).sub_const t_n).div_const H
  have hterm : ∀ k : Fin K, k ∈ (Finset.univ : Finset (Fin K)) →
      HasDerivAt (fun x : ℝ ↦ ((∑ j : Fin s, w j k * p.eval (c j)) / ((k.1 : ℝ) + 1)) *
        (((x - t_n) / H) ^ (k.1 + 1) - a0 ^ (k.1 + 1)))
        (((∑ j : Fin s, w j k * p.eval (c j)) * ((θ - t_n) / H) ^ k.1) / H) θ := fun k _ ↦ by
    have hpow := ((hlin.pow (k.1 + 1)).sub_const (a0 ^ (k.1 + 1))).const_mul
      ((∑ j : Fin s, w j k * p.eval (c j)) / ((k.1 : ℝ) + 1))
    convert hpow using 1
    have hk1 : ((k.1 : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hk1, hH]
  have hmul := ((HasDerivAt.fun_sum hterm).const_mul H).const_add v₀
  convert hmul using 1
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdiv : H * ((∑ j : Fin s, w j k * p.eval (c j)) * ((θ - t_n) / H) ^ k.1 / H) =
      (∑ j : Fin s, w j k * p.eval (c j)) * ((θ - t_n) / H) ^ k.1 := by field_simp [hH]
  rw [hdiv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private noncomputable def exactPolyStageVec {s K : ℕ} (M : ExplicitMRIMethod s K)
    (p : Polynomial ℝ) (t_n H y_n : ℝ) : Fin s → ℝ
  | i =>
    if _ : i.1 = 0 then y_n
    else
      let v₀ := ∑ j : Fin s, M.initWeights i j *
        (if _ : j.1 < i.1 then exactPolyStageVec M p t_n H y_n j else 0)
      coeffPolyAntideriv M.stageEnd (M.gamma i) (M.stageStart i) p t_n H v₀
        (M.stageThetaEnd t_n H i)
termination_by i => i.1

private lemma exactPolyStageVec_zero {s K : ℕ} [NeZero s] (M : ExplicitMRIMethod s K)
    (p : Polynomial ℝ) (t_n H y_n : ℝ) : exactPolyStageVec M p t_n H y_n 0 = y_n := by
  rw [exactPolyStageVec]; simp

private lemma exactPolyStageVec_succ {s K : ℕ} {M : ExplicitMRIMethod s K} (hExp : M.IsExplicit)
    (p : Polynomial ℝ) (t_n H y_n : ℝ) {i : Fin s} (hi : 0 < i.1) :
    exactPolyStageVec M p t_n H y_n i =
      coeffPolyAntideriv M.stageEnd (M.gamma i) (M.stageStart i) p t_n H
        (∑ j : Fin s, M.initWeights i j * exactPolyStageVec M p t_n H y_n j)
        (M.stageThetaEnd t_n H i) := by
  conv_lhs => rw [exactPolyStageVec]
  split_ifs with h0
  · exact (Nat.ne_of_gt hi h0).elim
  · dsimp only
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rfl
    · simp [(hExp i j (Fin.le_def.mpr (Nat.le_of_not_lt hj))).1]

private lemma integral_sub_poly_scaled (p : Polynomial ℝ) (t_n : ℝ) {H : ℝ} (hH : 0 < H)
    (y : ℝ → ℝ) (hyCont : ContinuousOn y (Set.Icc t_n (t_n + H)))
    (hyDeriv : ∀ θ ∈ Set.Ioo t_n (t_n + H), HasDerivAt y (p.eval ((θ - t_n) / H)) θ) :
    y (t_n + H) - y t_n = H * ∫ u in (0 : ℝ)..1, p.eval u := by
  have hcont : Continuous (fun x : ℝ ↦ p.eval ((x - t_n) / H)) := by
    simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt (by linarith))
    hyCont hyDeriv (hcont.intervalIntegrable t_n (t_n + H))
  have hchg := intervalIntegral.smul_integral_comp_add_mul
    (fun θ ↦ p.eval ((θ - t_n) / H)) H t_n (a := (0 : ℝ)) (b := 1)
  have hsim : (H • ∫ x in (0 : ℝ)..1, p.eval ((t_n + H * x - t_n) / H)) =
      H * ∫ x in (0 : ℝ)..1, p.eval x := by
    rw [smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [add_sub_cancel_left, mul_div_cancel_left₀ _ hH.ne']
  rw [hsim, mul_zero, add_zero, mul_one] at hchg
  rw [← hftc, hchg]

/-- Connection to `ExplicitMRIMethod.IsExactMRIStep` for pure-slow polynomial ODEs
`y'(θ) = p.eval ((θ - t_n) / H)`: when `M` is explicit with `stageStart last = 0`,
`stageEnd last = 1`, `initWeights last = δ_{j,0}`, and `HasMRIMainQuadratureOrder M dMain`, any
degree `p.natDegree ≤ dMain` gives an exact primary step `y_next = y (t_n + H)`. -/
theorem ExplicitMRIMethod.isExactMRIStep_poly_main {s K : ℕ} [NeZero s]
    {M : ExplicitMRIMethod s K} (hExp : M.IsExplicit)
    (hStart : M.stageStart (ExplicitMRIMethod.lastStage s) = 0)
    (hEnd : M.stageEnd (ExplicitMRIMethod.lastStage s) = 1)
    (hInit : ∀ j : Fin s, M.initWeights (ExplicitMRIMethod.lastStage s) j =
      if j.1 = 0 then 1 else 0)
    {dMain : ℕ} (hMain : HasMRIMainQuadratureOrder M dMain)
    {p : Polynomial ℝ} (hp : p.natDegree ≤ dMain)
    (t_n : ℝ) {H : ℝ} (hH : 0 < H) (y : ℝ → ℝ)
    (hyCont : ContinuousOn y (Set.Icc t_n (t_n + H)))
    (hyDeriv : ∀ θ ∈ Set.Ioo t_n (t_n + H), HasDerivAt y (p.eval ((θ - t_n) / H)) θ) :
    M.IsExactMRIStep (fun θ _ ↦ p.eval ((θ - t_n) / H)) 0 t_n H (y t_n) (y (t_n + H))
      (y t_n + H * ∫ u in (0 : ℝ)..1, M.embedForcing (fun t _ ↦ p.eval t) 0 1 0 u) := by
  set last := ExplicitMRIMethod.lastStage s
  let Y : Fin s → ℝ := exactPolyStageVec M p t_n H (y t_n)
  let v : Fin s → ℝ → ℝ := fun i θ ↦
    coeffPolyAntideriv M.stageEnd (M.gamma i) (M.stageStart i) p t_n H
      (∑ j : Fin s, M.initWeights i j * Y j) θ
  let v_tilde : ℝ → ℝ :=
    coeffPolyAntideriv M.stageEnd M.embedGamma (M.stageStart last) p t_n H (y t_n)
  have hY0 : Y 0 = y t_n := exactPolyStageVec_zero M p t_n H (y t_n)
  have hinit_last : (∑ j : Fin s, M.initWeights last j • Y j) = y t_n := by
    have heq : (fun j : Fin s ↦ M.initWeights last j • Y j) =
        fun j ↦ if j = 0 then y t_n else 0 := funext fun j ↦ by
      rw [hInit j, smul_eq_mul]
      by_cases hj : j = 0
      · subst hj; simp [hY0]
      · simp [hj]
    rw [Finset.sum_congr rfl fun j _ ↦ congrFun heq j]; simp
  have hlast_pos : 0 < last.1 := by
    by_contra h0
    have hl0 : last = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
    have h1 := hInit 0; rw [(hExp last 0 (by rw [hl0])).1] at h1; norm_num at h1
  have hy_sub := integral_sub_poly_scaled p t_n hH y hyCont hyDeriv
  have hY_last : Y last = y (t_n + H) := by
    have hY := exactPolyStageVec_succ hExp p t_n H (y t_n) hlast_pos
    change Y last = coeffPolyAntideriv M.stageEnd (M.gamma last) (M.stageStart last) p t_n H
      (∑ j : Fin s, M.initWeights last j • Y j) (M.stageThetaEnd t_n H last) at hY
    rw [hY, hinit_last]
    have hquad := hMain p hp
    rw [M.integral_stageForcing_poly_unit p last] at hquad
    simp only [coeffPolyAntideriv, ExplicitMRIMethod.stageThetaEnd_apply, hStart, hEnd,
      add_sub_cancel_left, mul_div_cancel_right₀ _ hH.ne', one_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero, mul_one]
    have hsum := (sum_div_swap (M.gamma last) (fun j ↦ p.eval (M.stageEnd j))).symm
    have hsum' : (∑ k : Fin K, (∑ j : Fin s, M.gamma last j k * p.eval (M.stageEnd j)) /
        ((k.1 : ℝ) + 1)) =
        ∑ j : Fin s, (∑ k : Fin K, M.gamma last j k / ((k.1 : ℝ) + 1)) * p.eval (M.stageEnd j) :=
      hsum
    rw [hsum', hquad, ← hy_sub]; ring
  have hvt_end : v_tilde (M.stageThetaEnd t_n H last) =
      y t_n + H * ∫ u in (0 : ℝ)..1, M.embedForcing (fun t _ ↦ p.eval t) 0 1 0 u := by
    rw [M.integral_embedForcing_poly_unit p]
    simp only [v_tilde, coeffPolyAntideriv, ExplicitMRIMethod.stageThetaEnd_apply, hStart, hEnd,
      add_sub_cancel_left, mul_div_cancel_right₀ _ hH.ne', one_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero, mul_one]
    have hsum := (sum_div_swap M.embedGamma (fun j ↦ p.eval (M.stageEnd j))).symm
    have hsum' : (∑ k : Fin K, (∑ j : Fin s, M.embedGamma j k * p.eval (M.stageEnd j)) /
        ((k.1 : ℝ) + 1)) =
        ∑ j : Fin s, (∑ k : Fin K, M.embedGamma j k / ((k.1 : ℝ) + 1)) * p.eval (M.stageEnd j) :=
      hsum
    rw [hsum']
  refine ⟨Y, v, v_tilde, ?_, ?_, ?_, hY_last.symm, hvt_end.symm⟩
  · refine ⟨hY0, fun i _ ↦ ?_, fun i _ θ _ ↦ ?_, fun i hi ↦ ?_⟩
    · exact coeffPolyAntideriv_start M.stageEnd (M.gamma i) (M.stageStart i) p t_n hH.ne' _
    · have hd := (hasDerivAt_coeffPolyAntideriv M.stageEnd (M.gamma i) (M.stageStart i) p t_n
        hH.ne' (∑ j : Fin s, M.initWeights i j * Y j) θ).hasDerivWithinAt
        (s := Set.Icc (M.stageThetaZero t_n H i) (M.stageThetaEnd t_n H i))
      simpa [ExplicitMRIMethod.stageForcing_apply, hH.ne', ExplicitMRIMethod.stageThetaEnd_apply,
        add_sub_cancel_left, mul_div_cancel_right₀ _ hH.ne'] using hd
    · exact exactPolyStageVec_succ hExp p t_n H (y t_n) hi
  · rw [hinit_last]
    exact coeffPolyAntideriv_start M.stageEnd M.embedGamma (M.stageStart last) p t_n hH.ne' (y t_n)
  · intro θ _
    have hd := (hasDerivAt_coeffPolyAntideriv M.stageEnd M.embedGamma (M.stageStart last) p t_n
      hH.ne' (y t_n) θ).hasDerivWithinAt
      (s := Set.Icc (M.stageThetaZero t_n H last) (M.stageThetaEnd t_n H last))
    simpa [ExplicitMRIMethod.embedForcing_apply, hH.ne', ExplicitMRIMethod.stageThetaEnd_apply,
      add_sub_cancel_left, mul_div_cancel_right₀ _ hH.ne'] using hd

/-- Connection to `ExplicitMRIMethod.IsExactMRIStep` for pure-slow polynomial ODEs when
`p.natDegree ≤ min dMain dEmbed`: both `y_next` and `y_tilde` equal `y (t_n + H)`. -/
theorem ExplicitMRIMethod.isExactMRIStep_poly {s K : ℕ} [NeZero s]
    {M : ExplicitMRIMethod s K} (hExp : M.IsExplicit)
    (hStart : M.stageStart (ExplicitMRIMethod.lastStage s) = 0)
    (hEnd : M.stageEnd (ExplicitMRIMethod.lastStage s) = 1)
    (hInit : ∀ j : Fin s, M.initWeights (ExplicitMRIMethod.lastStage s) j =
      if j.1 = 0 then 1 else 0)
    {dMain dEmbed : ℕ} (hMain : HasMRIMainQuadratureOrder M dMain)
    (hEmbed : HasMRIEmbedQuadratureOrder M dEmbed)
    {p : Polynomial ℝ} (hp : p.natDegree ≤ min dMain dEmbed)
    (t_n : ℝ) {H : ℝ} (hH : 0 < H) (y : ℝ → ℝ)
    (hyCont : ContinuousOn y (Set.Icc t_n (t_n + H)))
    (hyDeriv : ∀ θ ∈ Set.Ioo t_n (t_n + H), HasDerivAt y (p.eval ((θ - t_n) / H)) θ) :
    M.IsExactMRIStep (fun θ _ ↦ p.eval ((θ - t_n) / H)) 0 t_n H
      (y t_n) (y (t_n + H)) (y (t_n + H)) := by
  have hstep := M.isExactMRIStep_poly_main hExp hStart hEnd hInit hMain
    (le_trans hp (min_le_left _ _)) t_n hH y hyCont hyDeriv
  have hy_sub := integral_sub_poly_scaled p t_n hH y hyCont hyDeriv
  have hyt : y t_n + H * ∫ u in (0 : ℝ)..1, M.embedForcing (fun t _ ↦ p.eval t) 0 1 0 u =
      y (t_n + H) := by rw [hEmbed p (le_trans hp (min_le_right _ _)), ← hy_sub]; ring
  rwa [hyt] at hstep

/-- Direct `IsExactMRIStep` instantiation for `merk21Method`: exact main step up to degree `1`
and exact `(y_next, y_tilde)` pair at degree `0`. -/
theorem merk21Method_isExactMRIStep_poly {p : Polynomial ℝ} (t_n : ℝ) {H : ℝ} (hH : 0 < H)
    (y : ℝ → ℝ) (hyCont : ContinuousOn y (Set.Icc t_n (t_n + H)))
    (hyDeriv : ∀ θ ∈ Set.Ioo t_n (t_n + H), HasDerivAt y (p.eval ((θ - t_n) / H)) θ) :
    (p.natDegree ≤ 1 →
      merk21Method.IsExactMRIStep (fun θ _ ↦ p.eval ((θ - t_n) / H)) 0 t_n H (y t_n) (y (t_n + H))
        (y t_n + H * p.eval 0)) ∧
      (p.natDegree ≤ 0 →
        merk21Method.IsExactMRIStep (fun θ _ ↦ p.eval ((θ - t_n) / H)) 0 t_n H
          (y t_n) (y (t_n + H)) (y (t_n + H))) := by
  have hinit := merk_last_initWeights_eval.1
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have h := merk21Method.isExactMRIStep_poly_main merk21Method_isExplicit rfl rfl hinit
      merk21Method_mainQuadrature_order_and_sharp.1 hp t_n hH y hyCont hyDeriv
    rwa [(merk21Method_quadrature_eq p).2] at h
  · exact merk21Method.isExactMRIStep_poly merk21Method_isExplicit rfl rfl hinit
      merk21Method_mainQuadrature_order_and_sharp.1 merk21Method_embedQuadrature_order_and_sharp.1
      hp t_n hH y hyCont hyDeriv

/-- Direct `IsExactMRIStep` instantiation for `merk32Method`: exact main step up to degree `2`
and exact `(y_next, y_tilde)` pair up to degree `1`. -/
theorem merk32Method_isExactMRIStep_poly {p : Polynomial ℝ} (t_n : ℝ) {H : ℝ} (hH : 0 < H)
    (y : ℝ → ℝ) (hyCont : ContinuousOn y (Set.Icc t_n (t_n + H)))
    (hyDeriv : ∀ θ ∈ Set.Ioo t_n (t_n + H), HasDerivAt y (p.eval ((θ - t_n) / H)) θ) :
    (p.natDegree ≤ 2 →
      merk32Method.IsExactMRIStep (fun θ _ ↦ p.eval ((θ - t_n) / H)) 0 t_n H (y t_n) (y (t_n + H))
        (y t_n + H * p.eval (1 / 2))) ∧
      (p.natDegree ≤ 1 →
        merk32Method.IsExactMRIStep (fun θ _ ↦ p.eval ((θ - t_n) / H)) 0 t_n H
          (y t_n) (y (t_n + H)) (y (t_n + H))) := by
  have hinit := merk_last_initWeights_eval.2.1
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have h := merk32Method.isExactMRIStep_poly_main merk32Method_isExplicit rfl rfl hinit
      merk32Method_mainQuadrature_order_and_sharp.1 hp t_n hH y hyCont hyDeriv
    rwa [(merk32Method_quadrature_eq p).2] at h
  · exact merk32Method.isExactMRIStep_poly merk32Method_isExplicit rfl rfl hinit
      merk32Method_mainQuadrature_order_and_sharp.1 merk32Method_embedQuadrature_order_and_sharp.1
      hp t_n hH y hyCont hyDeriv

/-- Direct `IsExactMRIStep` instantiation for `merk43Method`: exact main step up to degree `3`
and exact `(y_next, y_tilde)` pair up to degree `2`. -/
theorem merk43Method_isExactMRIStep_poly {p : Polynomial ℝ} (t_n : ℝ) {H : ℝ} (hH : 0 < H)
    (y : ℝ → ℝ) (hyCont : ContinuousOn y (Set.Icc t_n (t_n + H)))
    (hyDeriv : ∀ θ ∈ Set.Ioo t_n (t_n + H), HasDerivAt y (p.eval ((θ - t_n) / H)) θ) :
    (p.natDegree ≤ 3 →
      merk43Method.IsExactMRIStep (fun θ _ ↦ p.eval ((θ - t_n) / H)) 0 t_n H (y t_n) (y (t_n + H))
        (y t_n + H * ((1 / 2 : ℝ) * p.eval 0 + 2 * p.eval (1 / 2) -
          (3 / 2 : ℝ) * p.eval (1 / 3)))) ∧
      (p.natDegree ≤ 2 →
        merk43Method.IsExactMRIStep (fun θ _ ↦ p.eval ((θ - t_n) / H)) 0 t_n H
          (y t_n) (y (t_n + H)) (y (t_n + H))) := by
  have hinit := merk_last_initWeights_eval.2.2.1
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have h := merk43Method.isExactMRIStep_poly_main merk43Method_isExplicit rfl rfl hinit
      merk43Method_mainQuadrature_order_and_sharp.1 hp t_n hH y hyCont hyDeriv
    rwa [(merk43Method_quadrature_eq p).2] at h
  · exact merk43Method.isExactMRIStep_poly merk43Method_isExplicit rfl rfl hinit
      merk43Method_mainQuadrature_order_and_sharp.1 merk43Method_embedQuadrature_order_and_sharp.1
      hp t_n hH y hyCont hyDeriv

/-- Direct `IsExactMRIStep` instantiation for `merk54Method`: exact superconvergent main step up
to degree `4` and exact `(y_next, y_tilde)` pair up to degree `3`. -/
theorem merk54Method_isExactMRIStep_poly {p : Polynomial ℝ} (t_n : ℝ) {H : ℝ} (hH : 0 < H)
    (y : ℝ → ℝ) (hyCont : ContinuousOn y (Set.Icc t_n (t_n + H)))
    (hyDeriv : ∀ θ ∈ Set.Ioo t_n (t_n + H), HasDerivAt y (p.eval ((θ - t_n) / H)) θ) :
    (p.natDegree ≤ 4 →
      merk54Method.IsExactMRIStep (fun θ _ ↦ p.eval ((θ - t_n) / H)) 0 t_n H (y t_n) (y (t_n + H))
        (y t_n + H * (-(5 / 6 : ℝ) * p.eval 0 + (14 / 3 : ℝ) * p.eval (1 / 2) -
          (27 / 2 : ℝ) * p.eval (1 / 3) + (32 / 3 : ℝ) * p.eval (1 / 4)))) ∧
      (p.natDegree ≤ 3 →
        merk54Method.IsExactMRIStep (fun θ _ ↦ p.eval ((θ - t_n) / H)) 0 t_n H
          (y t_n) (y (t_n + H)) (y (t_n + H))) := by
  have hinit := merk_last_initWeights_eval.2.2.2.1
  have hend := merk_last_initWeights_eval.2.2.2.2
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have h := merk54Method.isExactMRIStep_poly_main merk54Method_isExplicit rfl hend hinit
      merk54Method_mainQuadrature_order_and_sharp.1 hp t_n hH y hyCont hyDeriv
    rwa [(merk54Method_quadrature_eq p).2] at h
  · exact merk54Method.isExactMRIStep_poly merk54Method_isExplicit rfl hend hinit
      merk54Method_mainQuadrature_order_and_sharp.1
      merk54Method_embedQuadrature_order_and_sharp.1 hp t_n hH y hyCont hyDeriv

/-- Concrete degree-4 witness on `merk54Method`: for `y'(θ) = ((θ - t_n) / H) ^ 4` (`H > 0`), the
canonical antiderivative gives exact primary step `y(t_n + H) = y₀ + H / 5` and embedded error
`y_tilde - y_next = -(H / 30)`. -/
theorem merk54Method_isExactMRIStep_X_pow_four_witness (t_n : ℝ) {H : ℝ} (hH : 0 < H) (y₀ : ℝ) :
    let y := polyScaledAntideriv (Polynomial.X ^ 4) t_n H y₀
    merk54Method.IsExactMRIStep (fun θ _ ↦ ((θ - t_n) / H) ^ 4) 0 t_n H y₀
      (y₀ + H / 5) (y₀ + H / 6) ∧ y (t_n + H) = y₀ + H / 5 := by
  intro y
  have hyCont : ContinuousOn y (Set.Icc t_n (t_n + H)) :=
    HasDerivAt.continuousOn fun θ _ ↦ hasDerivAt_polyScaledAntideriv (Polynomial.X ^ 4) t_n hH.ne'
      y₀ θ
  have hyDeriv : ∀ θ ∈ Set.Ioo t_n (t_n + H),
      HasDerivAt y ((Polynomial.X ^ 4 : Polynomial ℝ).eval ((θ - t_n) / H)) θ :=
    fun θ _ ↦ hasDerivAt_polyScaledAntideriv (Polynomial.X ^ 4) t_n hH.ne' y₀ θ
  have hy_end : y (t_n + H) = y₀ + H / 5 := by
    simp [y, polyScaledAntideriv_apply, Finset.sum_range_succ, Polynomial.coeff_X_pow]
    field_simp [hH.ne']; ring
  have hstep := (merk54Method_isExactMRIStep_poly (p := Polynomial.X ^ 4) t_n hH y hyCont
    hyDeriv).1 (by simp)
  simp only [hy_end, Polynomial.eval_pow, Polynomial.eval_X] at hstep
  have hy0 : y t_n = y₀ := polyScaledAntideriv_at_t_n _ _ _ _
  have hemb :
      y₀ + H * (-(5 / 6 : ℝ) * 0 ^ 4 + (14 / 3 : ℝ) * (1 / 2) ^ 4 -
        (27 / 2 : ℝ) * (1 / 3) ^ 4 + (32 / 3 : ℝ) * (1 / 4) ^ 4) = y₀ + H / 6 := by ring
  rw [hy0, hemb] at hstep
  exact ⟨hstep, hy_end⟩

end ExactPolynomialSteps

end Papers.arxiv_2510_14964
