module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Ghasemi, Murray Marshall, "Lower
   Bound for a Polynomial on a product of hyperellipsoids using geometric programming",
   arXiv:2510.03105, https://arxiv.org/abs/2510.03105. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03105.Defs
public import Mathlib.Data.EReal.Operations

import Papers.arxiv_2510_03105.HurwitzAgiform
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Real

/-!
# Unconstrained Geometric-Programming Lower Bound for Real Polynomials

Formalization of the unconstrained geometric-programming polynomial lower bound
(`arXiv:2510.03105`, Section 2):

* **Unconstrained geometric program**: `gpSummand`, `gpObjective`, `GPFeasible`, `gpRho`, and
  `gpLowerBound`.
* **Binomial-square certificate and global lower bound**: `isSumOfBinomialSquares_of_gpFeasible`,
  Weierstrass attainment `exists_isMinOn_gpFeasible`, `exists_gpLowerBound_eq_coe_of_nonempty`,
  `isSumOfBinomialSquares_sub_C_of_le_gpLowerBound`, and `gpLowerBound_le_eval`.
* **Feasibility and emptiness criteria**: equivalence of empty feasible set with `gpRho = ⊤` and
  `gpLowerBound = ⊥`, sufficient nonemptiness condition `deltaEqSet d f = ∅` with positive pure
  degree-`d` coefficients (together with a counterexample showing non-necessity), the strict-degree
  dichotomy `f.totalDegree < d`, and the full geometric-program feasibility classification.

## Main declarations

* `Papers.arxiv_2510_03105.gpObjective`,
  `Papers.arxiv_2510_03105.GPFeasible`,
  `Papers.arxiv_2510_03105.gpRho`,
  `Papers.arxiv_2510_03105.gpLowerBound`.
* `Papers.arxiv_2510_03105.isSumOfBinomialSquares_of_gpFeasible`,
  `Papers.arxiv_2510_03105.exists_isMinOn_gpFeasible`,
  `Papers.arxiv_2510_03105.exists_gpLowerBound_eq_coe_of_nonempty`,
  `Papers.arxiv_2510_03105.isSumOfBinomialSquares_sub_C_of_le_gpLowerBound`,
  `Papers.arxiv_2510_03105.gpLowerBound_le_eval`.
* `Papers.arxiv_2510_03105.gpRho_eq_top_iff`,
  `Papers.arxiv_2510_03105.gpLowerBound_eq_bot_iff`,
  `Papers.arxiv_2510_03105.gpFeasible_nonempty_of_deltaEqSet_empty`,
  `Papers.arxiv_2510_03105.gpLowerBound_of_totalDegree_lt`,
  `Papers.arxiv_2510_03105.gpFeasible_posynomial_or_empty`.

## Source correspondence

Corresponds to `new_short_version3.tex` (`arXiv:2510.03105`,
Section 2, lines 119–151, Theorem 2.1 and Program (1)).
-/

@[expose] public section

namespace Papers.arxiv_2510_03105

open MvPolynomial

section UnconstrainedProgram

variable {n : ℕ}

/-- A single `α ∈ Δ(f)^{<d}` summand in the unconstrained geometric program objective:
`(d - |α|) * ((f_α / d) ^ d * ∏ i, α_i ^ α_i / z_{α,i} ^ α_i) ^ (1 / (d - |α|))`. -/
noncomputable def gpSummand (d : ℕ) (f : MvPolynomial (Fin n) ℝ)
    (z : (Fin n →₀ ℕ) → Fin n → ℝ) (α : Fin n →₀ ℕ) : ℝ :=
  ((d - multiIndexNorm α : ℕ) : ℝ) *
    ((f.coeff α / (d : ℝ)) ^ d *
      ∏ i : Fin n, ((α i : ℝ) ^ α i / z α i ^ α i)) ^
        (1 / ((d - multiIndexNorm α : ℕ) : ℝ))

/-- Definitional formula for `gpSummand`. -/
theorem gpSummand_def (d : ℕ) (f : MvPolynomial (Fin n) ℝ)
    (z : (Fin n →₀ ℕ) → Fin n → ℝ) (α : Fin n →₀ ℕ) :
    gpSummand d f z α =
      ((d - multiIndexNorm α : ℕ) : ℝ) *
        ((f.coeff α / (d : ℝ)) ^ d *
          ∏ i : Fin n, ((α i : ℝ) ^ α i / z α i ^ α i)) ^
            (1 / ((d - multiIndexNorm α : ℕ) : ℝ)) := rfl

/-- Objective function of the unconstrained geometric program for `f` of degree at most `d`. -/
noncomputable def gpObjective (d : ℕ) (f : MvPolynomial (Fin n) ℝ)
    (z : (Fin n →₀ ℕ) → Fin n → ℝ) : ℝ :=
  ∑ α ∈ deltaLtSet d f, gpSummand d f z α

/-- Definitional formula for `gpObjective`. -/
theorem gpObjective_def (d : ℕ) (f : MvPolynomial (Fin n) ℝ)
    (z : (Fin n →₀ ℕ) → Fin n → ℝ) :
    gpObjective d f z = ∑ α ∈ deltaLtSet d f, gpSummand d f z α := rfl

/-- Feasibility predicate for the unconstrained geometric program for `f` at degree `d`. -/
def GPFeasible (d : ℕ) (f : MvPolynomial (Fin n) ℝ)
    (z : (Fin n →₀ ℕ) → Fin n → ℝ) : Prop :=
  (∀ α ∈ deltaSet d f, ∀ i : Fin n, 0 ≤ z α i) ∧
  (∀ α ∈ deltaSet d f, ∀ i : Fin n, z α i = 0 ↔ α i = 0) ∧
  (∀ i : Fin n, ∑ α ∈ deltaSet d f, z α i ≤ diagCoeff f d i) ∧
  (∀ α ∈ deltaEqSet d f,
    ∏ i : Fin n, (z α i / (α i : ℝ)) ^ α i = (f.coeff α / (d : ℝ)) ^ d)

/-- Definitional formula for `GPFeasible`. -/
theorem gpFeasible_def (d : ℕ) (f : MvPolynomial (Fin n) ℝ)
    (z : (Fin n →₀ ℕ) → Fin n → ℝ) :
    GPFeasible d f z =
      ((∀ α ∈ deltaSet d f, ∀ i : Fin n, 0 ≤ z α i) ∧
       (∀ α ∈ deltaSet d f, ∀ i : Fin n, z α i = 0 ↔ α i = 0) ∧
       (∀ i : Fin n, ∑ α ∈ deltaSet d f, z α i ≤ diagCoeff f d i) ∧
       (∀ α ∈ deltaEqSet d f,
         ∏ i : Fin n, (z α i / (α i : ℝ)) ^ α i = (f.coeff α / (d : ℝ)) ^ d)) := rfl

/-- Characterization of `GPFeasible`. -/
@[simp, grind =] theorem gpFeasible_iff {d : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {z : (Fin n →₀ ℕ) → Fin n → ℝ} :
    GPFeasible d f z ↔
      (∀ α ∈ deltaSet d f, ∀ i : Fin n, 0 ≤ z α i) ∧
      (∀ α ∈ deltaSet d f, ∀ i : Fin n, z α i = 0 ↔ α i = 0) ∧
      (∀ i : Fin n, ∑ α ∈ deltaSet d f, z α i ≤ diagCoeff f d i) ∧
      (∀ α ∈ deltaEqSet d f,
        ∏ i : Fin n, (z α i / (α i : ℝ)) ^ α i = (f.coeff α / (d : ℝ)) ^ d) :=
  Iff.rfl

/-- Optimal value `\rho(f)` of the unconstrained geometric program in `EReal` (`⊤` when
infeasible). -/
noncomputable def gpRho (d : ℕ) (f : MvPolynomial (Fin n) ℝ) : EReal :=
  sInf ((fun z ↦ (gpObjective d f z : EReal)) '' {z | GPFeasible d f z})

/-- Definitional formula for `gpRho`. -/
theorem gpRho_def (d : ℕ) (f : MvPolynomial (Fin n) ℝ) :
    gpRho d f =
      sInf ((fun z ↦ (gpObjective d f z : EReal)) '' {z | GPFeasible d f z}) := rfl

/-- Unconstrained geometric-programming lower bound `f_{\mathrm{gp}} = f(0) - \rho(f)` in
`EReal` (`⊥` when infeasible). -/
noncomputable def gpLowerBound (d : ℕ) (f : MvPolynomial (Fin n) ℝ) : EReal :=
  ((eval 0 f : ℝ) : EReal) - gpRho d f

/-- Definitional formula for `gpLowerBound`. -/
theorem gpLowerBound_def (d : ℕ) (f : MvPolynomial (Fin n) ℝ) :
    gpLowerBound d f = ((eval 0 f : ℝ) : EReal) - gpRho d f := rfl

end UnconstrainedProgram

section BinomialSquareCertificate

variable {n : ℕ}

/-- Every summand `gpSummand d f z α` is nonnegative when `d` is even and `z α` is
nonnegative. -/
theorem gpSummand_nonneg {d : ℕ} (hd_even : Even d) (f : MvPolynomial (Fin n) ℝ)
    {z : (Fin n →₀ ℕ) → Fin n → ℝ} {α : Fin n →₀ ℕ} (hz : ∀ i : Fin n, 0 ≤ z α i) :
    0 ≤ gpSummand d f z α := by
  rw [gpSummand_def]
  refine mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (mul_nonneg ?_ ?_) _)
  · rw [div_pow, ← Even.pow_abs hd_even]
    positivity
  · exact Finset.prod_nonneg fun i _ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (pow_nonneg (hz i) _)

/-- The objective `gpObjective d f z` is nonnegative for every feasible `z` when `d` is even. -/
theorem gpObjective_nonneg {d : ℕ} (hd_even : Even d) (f : MvPolynomial (Fin n) ℝ)
    {z : (Fin n →₀ ℕ) → Fin n → ℝ} (hz : GPFeasible d f z) :
    0 ≤ gpObjective d f z := by
  rw [gpObjective_def]
  exact Finset.sum_nonneg fun α hα ↦
    gpSummand_nonneg hd_even f (hz.1 α (Finset.mem_filter.mp hα).1)

/-- For any even integer `d ≥ 2`, polynomial `f` with `f.totalDegree ≤ d`, and feasible point
`z`, `f - C (eval 0 f - gpObjective d f z)` is a sum of binomial squares. -/
theorem isSumOfBinomialSquares_of_gpFeasible {d : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    {f : MvPolynomial (Fin n) ℝ} (hf : f.totalDegree ≤ d)
    {z : (Fin n →₀ ℕ) → Fin n → ℝ} (hz : GPFeasible d f z) :
    IsSumOfBinomialSquares (f - C (eval 0 f - gpObjective d f z)) := by
  obtain ⟨m, rfl⟩ := hd_even
  have hm2 : m + m = 2 * m := (two_mul m).symm
  rw [hm2] at hd hf hz ⊢
  have hm : 1 ≤ m := by omega
  obtain ⟨hz_nn, hz_zero, hz_ineq, hz_eq⟩ := hz
  have hdecomp := poly_decomp_omega hd hf
  have homega_split : ∑ α ∈ omegaSet (2 * m) f, C (f.coeff α) * monomial α 1 =
      ∑ α ∈ deltaLtSet (2 * m) f, C (f.coeff α) * monomial α 1 +
      ∑ α ∈ deltaEqSet (2 * m) f, C (f.coeff α) * monomial α 1 +
      ∑ α ∈ omegaSet (2 * m) f \ deltaSet (2 * m) f, C (f.coeff α) * monomial α 1 := by
    rw [← Finset.sum_sdiff (deltaSet_subset_omegaSet (2 * m) f),
      sum_deltaSet_eq_add (2 * m) f (fun α ↦ C (f.coeff α) * monomial α 1), add_comm]
  have hdiag_split : ∑ i : Fin n, C (diagCoeff f (2 * m) i) * X i ^ (2 * m) =
      ∑ i : Fin n, C (diagCoeff f (2 * m) i - ∑ α ∈ deltaSet (2 * m) f, z α i) *
        X i ^ (2 * m) +
      ∑ α ∈ deltaLtSet (2 * m) f, (∑ i : Fin n, C (z α i) * X i ^ (2 * m)) +
      ∑ α ∈ deltaEqSet (2 * m) f, (∑ i : Fin n, C (z α i) * X i ^ (2 * m)) := by
    have hi_term : ∀ i : Fin n, C (diagCoeff f (2 * m) i) * X i ^ (2 * m) =
        C (diagCoeff f (2 * m) i - ∑ α ∈ deltaSet (2 * m) f, z α i) * X i ^ (2 * m) +
        ∑ α ∈ deltaSet (2 * m) f, C (z α i) * X i ^ (2 * m) := by
      intro i
      rw [map_sub, map_sum, sub_mul, Finset.sum_mul, sub_add_cancel]
    have hswap : (∑ i : Fin n, ∑ α ∈ deltaSet (2 * m) f, C (z α i) * X i ^ (2 * m)) =
        ∑ α ∈ deltaLtSet (2 * m) f, (∑ i : Fin n, C (z α i) * X i ^ (2 * m)) +
        ∑ α ∈ deltaEqSet (2 * m) f, (∑ i : Fin n, C (z α i) * X i ^ (2 * m)) := by
      rw [Finset.sum_comm, sum_deltaSet_eq_add (2 * m) f
        (fun α ↦ ∑ i : Fin n, C (z α i) * X i ^ (2 * m))]
    rw [Finset.sum_congr rfl (fun i _ ↦ hi_term i), Finset.sum_add_distrib, hswap, ← add_assoc]
  have hobj_sum : (C (gpObjective (2 * m) f z) : MvPolynomial (Fin n) ℝ) =
      ∑ α ∈ deltaLtSet (2 * m) f, C (gpSummand (2 * m) f z α) := by
    rw [gpObjective_def, map_sum]
  have hpoly_id : f - C (eval 0 f - gpObjective (2 * m) f z) =
      (∑ i : Fin n, C (diagCoeff f (2 * m) i - ∑ α ∈ deltaSet (2 * m) f, z α i) *
        X i ^ (2 * m)) +
      (∑ α ∈ omegaSet (2 * m) f \ deltaSet (2 * m) f, C (f.coeff α) * monomial α 1) +
      (∑ α ∈ deltaLtSet (2 * m) f,
        (∑ i : Fin n, C (z α i) * X i ^ (2 * m) + C (gpSummand (2 * m) f z α) +
          C (f.coeff α) * monomial α 1)) +
      (∑ α ∈ deltaEqSet (2 * m) f,
        (∑ i : Fin n, C (z α i) * X i ^ (2 * m) + C (f.coeff α) * monomial α 1)) := by
    have hlt_eq : ∑ α ∈ deltaLtSet (2 * m) f,
        (∑ i : Fin n, C (z α i) * X i ^ (2 * m) + C (gpSummand (2 * m) f z α) +
          C (f.coeff α) * monomial α 1) =
        (∑ α ∈ deltaLtSet (2 * m) f, ∑ i : Fin n, C (z α i) * X i ^ (2 * m)) +
        (∑ α ∈ deltaLtSet (2 * m) f, C (gpSummand (2 * m) f z α)) +
        (∑ α ∈ deltaLtSet (2 * m) f, C (f.coeff α) * monomial α 1) := by
      simp_rw [Finset.sum_add_distrib]
    have heq_eq : ∑ α ∈ deltaEqSet (2 * m) f,
        (∑ i : Fin n, C (z α i) * X i ^ (2 * m) + C (f.coeff α) * monomial α 1) =
        (∑ α ∈ deltaEqSet (2 * m) f, ∑ i : Fin n, C (z α i) * X i ^ (2 * m)) +
        (∑ α ∈ deltaEqSet (2 * m) f, C (f.coeff α) * monomial α 1) := by
      simp_rw [Finset.sum_add_distrib]
    have hsub_C : (C (eval 0 f - gpObjective (2 * m) f z) : MvPolynomial (Fin n) ℝ) =
        C (eval 0 f) - ∑ α ∈ deltaLtSet (2 * m) f, C (gpSummand (2 * m) f z α) := by
      rw [map_sub, hobj_sum]
    rw [hlt_eq, heq_eq, hsub_C]
    conv_lhs =>
      arg 1
      rw [hdecomp, hdiag_split, homega_split]
    ring
  rw [hpoly_id]
  refine (((IsSumOfBinomialSquares.sum fun i _ ↦ ?_).add
    (IsSumOfBinomialSquares.sum fun α hα ↦ ?_)).add
    (IsSumOfBinomialSquares.sum fun α hα ↦ ?_)).add
    (IsSumOfBinomialSquares.sum fun α hα ↦ ?_)
  · have hc_nn : 0 ≤ diagCoeff f (2 * m) i - ∑ α ∈ deltaSet (2 * m) f, z α i :=
      sub_nonneg.mpr (hz_ineq i)
    rw [X_pow_eq_monomial]
    refine isSumOfBinomialSquares_of_isSquare_monomial
      ⟨C (Real.sqrt (diagCoeff f (2 * m) i - ∑ α ∈ deltaSet (2 * m) f, z α i)) *
        monomial (Finsupp.single i m) 1, ?_⟩
    rw [C_mul_monomial, mul_one, C_mul_monomial, mul_one, monomial_mul_monomial,
      Real.mul_self_sqrt hc_nn, ← Finsupp.single_add, two_mul]
  · rw [Finset.mem_sdiff] at hα
    have hsq : IsSquare (C (f.coeff α) * monomial α 1 : MvPolynomial (Fin n) ℝ) := by
      by_contra hnsq
      exact hα.2 (mem_deltaSet_iff.mpr ⟨hα.1, hnsq⟩)
    exact isSumOfBinomialSquares_of_isSquare_monomial hsq
  · have hα_delta : α ∈ deltaSet (2 * m) f := (mem_deltaLtSet_iff.mp hα).1
    simpa only [gpSummand] using
      isSumOfBinomialSquares_gp_summand_lt hm hα (z α) (hz_nn α hα_delta) (hz_zero α hα_delta)
  · have hα_delta : α ∈ deltaSet (2 * m) f := (mem_deltaEqSet_iff.mp hα).1
    exact isSumOfBinomialSquares_gp_summand_eq hm hα (z α) (hz_nn α hα_delta)
      (hz_zero α hα_delta) (hz_eq α hα)

end BinomialSquareCertificate

section AttainmentAndLowerBound

variable {n : ℕ}

private lemma exists_coe_eq_sInf_image_of_nonneg {α : Type*} {S : Set α} {φ : α → ℝ}
    (hne : S.Nonempty) (hnn : ∀ x ∈ S, 0 ≤ φ x) :
    ∃ r : ℝ, 0 ≤ r ∧ sInf ((fun x ↦ (φ x : EReal)) '' S) = (r : EReal) ∧
      IsGLB (φ '' S) r := by
  have himg_ne : (φ '' S).Nonempty := hne.image φ
  have hbdd : BddBelow (φ '' S) := ⟨0, by rintro y ⟨x, hx, rfl⟩; exact hnn x hx⟩
  let r : ℝ := sInf (φ '' S)
  have hr_glb : IsGLB (φ '' S) r := isGLB_csInf himg_ne hbdd
  have hr_nn : 0 ≤ r := hr_glb.2 (by rintro y ⟨x, hx, rfl⟩; exact hnn x hx)
  refine ⟨r, hr_nn, ?_, hr_glb⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨x₀, hx₀⟩ := hne
    let a : EReal := sInf ((fun x ↦ (φ x : EReal)) '' S)
    have htop_lt : a < ⊤ :=
      (sInf_le (Set.mem_image_of_mem _ hx₀)).trans_lt (EReal.coe_lt_top (φ x₀))
    have hbot_le : ((0 : ℝ) : EReal) ≤ a :=
      le_sInf (by rintro y ⟨x, hx, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hnn x hx))
    have hne_top : a ≠ ⊤ := htop_lt.ne
    have hne_bot : a ≠ ⊥ := fun hbot ↦ by
      rw [hbot] at hbot_le
      exact absurd hbot_le (not_le_of_gt (EReal.bot_lt_coe 0))
    have ha_eq : (a.toReal : EReal) = a := EReal.coe_toReal hne_top hne_bot
    change a ≤ (r : EReal)
    rw [← ha_eq, EReal.coe_le_coe_iff]
    refine hr_glb.2 ?_
    rintro y ⟨x, hx, rfl⟩
    have hle : (a.toReal : EReal) ≤ (φ x : EReal) := by
      rw [ha_eq]
      exact sInf_le (Set.mem_image_of_mem _ hx)
    exact EReal.coe_le_coe_iff.mp hle
  · refine le_sInf ?_
    rintro y ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hr_glb.1 (Set.mem_image_of_mem φ hx))

private lemma continuous_finset_sum' {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ)
    [TopologicalSpace α] (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod' {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ)
    [TopologicalSpace α] (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_sum' {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ)
    [TopologicalSpace α] {K : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) K) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_prod' {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ)
    [TopologicalSpace α] {K : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) K) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Weierstrass attainment for the unconstrained geometric program: whenever the feasible set
is nonempty (for even `d ≥ 2`), there exists a feasible point attaining the infimum `gpRho d f`. -/
theorem exists_isMinOn_gpFeasible {d : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (f : MvPolynomial (Fin n) ℝ) (hne : {z | GPFeasible d f z}.Nonempty) :
    ∃ z, GPFeasible d f z ∧ gpRho d f = (gpObjective d f z : EReal) := by
  classical
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨hz₀_nn, hz₀_zero, hz₀_ineq, hz₀_eq⟩ := hz₀
  let S : Finset (Fin n →₀ ℕ) := deltaSet d f
  let M₀ : ℝ := gpObjective d f z₀
  have hM₀_nn : 0 ≤ M₀ := gpObjective_nonneg hd_even f ⟨hz₀_nn, hz₀_zero, hz₀_ineq, hz₀_eq⟩
  have hM₀1_pos : 0 < M₀ + 1 := by linarith
  let A : (Fin n →₀ ℕ) → ℝ := fun α ↦
    (f.coeff α / (d : ℝ)) ^ d * ∏ j : Fin n, (α j : ℝ) ^ α j
  have hA_pos : ∀ α ∈ S, 0 < A α := by
    intro α hα
    have hfα : f.coeff α ≠ 0 := coeff_ne_zero_of_mem_deltaSet hα
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    dsimp [A]
    refine mul_pos ?_ (Finset.prod_pos fun j _ ↦ ?_)
    · rw [div_pow, ← Even.pow_abs hd_even]
      positivity
    · by_cases hαj : α j = 0
      · simp [hαj]
      · have hpos : (0 : ℝ) < (α j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hαj)
        positivity
  let U₀ : Fin n → ℝ := fun j ↦ max (diagCoeff f d j) 1
  have hU₀_ge_one : ∀ j : Fin n, 1 ≤ U₀ j := fun j ↦ le_max_right _ _
  have hU₀_pos : ∀ j : Fin n, 0 < U₀ j := fun j ↦ lt_of_lt_of_le zero_lt_one (hU₀_ge_one j)
  have hz_le_U₀ : ∀ z, GPFeasible d f z → ∀ α ∈ S, ∀ j : Fin n, z α j ≤ U₀ j := by
    intro z hz α hα j
    have hsingle : z α j ≤ ∑ β ∈ S, z β j :=
      Finset.single_le_sum (fun β hβ ↦ hz.1 β hβ j) hα
    exact hsingle.trans ((hz.2.2.1 j).trans (le_max_left _ _))
  let c : (Fin n →₀ ℕ) → ℝ := fun α ↦
    if _ : multiIndexNorm α < d then
      A α / ((M₀ + 1) / ((d - multiIndexNorm α : ℕ) : ℝ)) ^ (d - multiIndexNorm α)
    else A α
  have hc_pos : ∀ α ∈ S, 0 < c α := by
    intro α hα
    dsimp [c]
    split_ifs with hlt
    · have hk_pos : (0 : ℝ) < ((d - multiIndexNorm α : ℕ) : ℝ) := by
        rw [Nat.cast_pos]
        omega
      exact div_pos (hA_pos α hα) (pow_pos (div_pos hM₀1_pos hk_pos) _)
    · exact hA_pos α hα
  have hprod_ge_c : ∀ z, GPFeasible d f z → gpObjective d f z ≤ M₀ →
      ∀ α ∈ S, c α ≤ ∏ j : Fin n, z α j ^ α j := by
    intro z hz hobj_le α hα
    have hP_pos : 0 < ∏ j : Fin n, z α j ^ α j := by
      refine Finset.prod_pos fun j _ ↦ ?_
      by_cases hαj : α j = 0
      · simp [hαj]
      · have hzj_pos : 0 < z α j :=
          lt_of_le_of_ne (hz.1 α hα j) (fun h ↦ hαj ((hz.2.1 α hα j).mp h.symm))
        exact pow_pos hzj_pos _
    dsimp [c]
    split_ifs with hlt
    · have hα_lt : α ∈ deltaLtSet d f := mem_deltaLtSet_iff.mpr ⟨hα, hlt⟩
      have hterm_le : gpSummand d f z α ≤ M₀ + 1 := by
        have hsingle : gpSummand d f z α ≤ gpObjective d f z := by
          rw [gpObjective_def]
          exact Finset.single_le_sum
            (fun β hβ ↦ gpSummand_nonneg hd_even f (hz.1 β (mem_deltaLtSet_iff.mp hβ).1)) hα_lt
        linarith
      let k : ℕ := d - multiIndexNorm α
      have hk_pos : 0 < k := by omega
      have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hprod_div : (f.coeff α / (d : ℝ)) ^ d *
          ∏ j : Fin n, ((α j : ℝ) ^ α j / z α j ^ α j) =
          A α / ∏ j : Fin n, z α j ^ α j := by
        rw [Finset.prod_div_distrib]
        dsimp [A]
        ring
      rw [gpSummand_def, hprod_div] at hterm_le
      have hpow_le : (A α / ∏ j : Fin n, z α j ^ α j) ^ (1 / (k : ℝ)) ≤
          (M₀ + 1) / (k : ℝ) := by
        have h1 : (k : ℝ) * (A α / ∏ j : Fin n, z α j ^ α j) ^ (1 / (k : ℝ)) ≤ M₀ + 1 :=
          hterm_le
        rwa [le_div_iff₀' hk_rpos]
      have hrpow_le : ((A α / ∏ j : Fin n, z α j ^ α j) ^ (1 / (k : ℝ))) ^ k ≤
          ((M₀ + 1) / (k : ℝ)) ^ k :=
        pow_le_pow_left₀ (Real.rpow_nonneg (div_nonneg (hA_pos α hα).le hP_pos.le) _) hpow_le k
      have hcancel : ((A α / ∏ j : Fin n, z α j ^ α j) ^ (1 / (k : ℝ))) ^ k =
          A α / ∏ j : Fin n, z α j ^ α j := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (hA_pos α hα).le hP_pos.le),
          one_div_mul_cancel hk_rpos.ne', Real.rpow_one]
      rw [hcancel] at hrpow_le
      have hden_pos : 0 < ((M₀ + 1) / (k : ℝ)) ^ k := pow_pos (div_pos hM₀1_pos hk_rpos) k
      rw [div_le_iff₀ hP_pos] at hrpow_le
      rw [div_le_iff₀ hden_pos, mul_comm]
      exact hrpow_le
    · have hnorm_eq : multiIndexNorm α = d :=
        le_antisymm (multiIndexNorm_le_of_mem_deltaSet hα) (not_lt.mp hlt)
      have hα_eq : α ∈ deltaEqSet d f := mem_deltaEqSet_iff.mpr ⟨hα, hnorm_eq⟩
      have heq := hz.2.2.2 α hα_eq
      have hmul : (∏ j : Fin n, (z α j / (α j : ℝ)) ^ α j) * ∏ j : Fin n, (α j : ℝ) ^ α j =
          ∏ j : Fin n, z α j ^ α j := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hαj : α j = 0
        · simp [hαj]
        · have hαj_pos : (0 : ℝ) < (α j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hαj)
          rw [div_pow, div_mul_cancel₀ _ (pow_pos hαj_pos _).ne']
      rw [← hmul, heq]
  let Q : (Fin n →₀ ℕ) → Fin n → ℝ := fun α i ↦
    ∏ j ∈ Finset.univ.erase i, U₀ j ^ α j
  have hQ_pos : ∀ α i, 0 < Q α i := fun α i ↦
    Finset.prod_pos fun j _ ↦ pow_pos (hU₀_pos j) _
  let δ : (Fin n →₀ ℕ) → Fin n → ℝ := fun α i ↦
    min (z₀ α i) ((c α / Q α i) ^ (1 / (α i : ℝ)))
  have hδ_pos : ∀ α ∈ S, ∀ i : Fin n, α i ≠ 0 → 0 < δ α i := by
    intro α hα i hαi
    refine lt_min ?_ (Real.rpow_pos_of_pos (div_pos (hc_pos α hα) (hQ_pos α i)) _)
    exact lt_of_le_of_ne (hz₀_nn α hα i) (fun h ↦ hαi ((hz₀_zero α hα i).mp h.symm))
  have hz_ge_δ : ∀ z, GPFeasible d f z → gpObjective d f z ≤ M₀ →
      ∀ α ∈ S, ∀ i : Fin n, α i ≠ 0 → δ α i ≤ z α i := by
    intro z hz hobj_le α hα i hαi
    refine min_le_of_right_le ?_
    have hP_le : ∏ j : Fin n, z α j ^ α j ≤ z α i ^ α i * Q α i := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ z α j ^ α j) (Finset.mem_univ i)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hz.1 α hα i) _)
      dsimp [Q]
      induction (Finset.univ.erase i) using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj]
        exact mul_le_mul (pow_le_pow_left₀ (hz.1 α hα j) (hz_le_U₀ z hz α hα j) _) ih
          (Finset.prod_nonneg fun k _ ↦ pow_nonneg (hz.1 α hα k) _)
          (pow_nonneg (hU₀_pos j).le _)
    have hc_le : c α / Q α i ≤ z α i ^ α i := by
      rw [div_le_iff₀ (hQ_pos α i)]
      exact (hprod_ge_c z hz hobj_le α hα).trans hP_le
    have hαi_pos : (0 : ℝ) < (α i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hαi)
    have hrpow_le := Real.rpow_le_rpow (div_nonneg (hc_pos α hα).le (hQ_pos α i).le) hc_le
      (one_div_nonneg.mpr hαi_pos.le)
    have hpow_cancel : (z α i ^ α i) ^ (1 / (α i : ℝ)) = z α i := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hz.1 α hα i),
        mul_one_div_cancel hαi_pos.ne', Real.rpow_one]
    rwa [hpow_cancel] at hrpow_le
  let lo : S → Fin n → ℝ := fun α i ↦ if α.1 i = 0 then 0 else δ α.1 i
  let hi : S → Fin n → ℝ := fun α i ↦ if α.1 i = 0 then 0 else diagCoeff f d i
  let K : Set (S → Fin n → ℝ) :=
    Set.pi Set.univ fun α ↦ Set.pi Set.univ fun i ↦ Set.Icc (lo α i) (hi α i)
  have hK_compact : IsCompact K :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  let C : Set (S → Fin n → ℝ) := K ∩
    {y | (∀ i : Fin n, ∑ α : S, y α i ≤ diagCoeff f d i) ∧
         (∀ α (hα : α ∈ deltaEqSet d f),
           ∏ i : Fin n, (y ⟨α, (mem_deltaEqSet_iff.mp hα).1⟩ i / (α i : ℝ)) ^ α i =
             (f.coeff α / (d : ℝ)) ^ d)}
  have hC_closed : IsClosed
      {y : S → Fin n → ℝ |
        (∀ i : Fin n, ∑ α : S, y α i ≤ diagCoeff f d i) ∧
        (∀ α (hα : α ∈ deltaEqSet d f),
          ∏ i : Fin n, (y ⟨α, (mem_deltaEqSet_iff.mp hα).1⟩ i / (α i : ℝ)) ^ α i =
            (f.coeff α / (d : ℝ)) ^ d)} := by
    refine IsClosed.and ?_ ?_
    · rw [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
      exact continuous_finset_sum' Finset.univ _ fun α _ ↦
        (continuous_apply i).comp (continuous_apply α)
    · simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun α ↦ isClosed_iInter fun hα ↦ isClosed_eq ?_ continuous_const
      let idx : S := ⟨α, (mem_deltaEqSet_iff.mp hα).1⟩
      exact continuous_finset_prod' Finset.univ _ fun i _ ↦
        Continuous.pow (Continuous.div_const ((continuous_apply i).comp
          (continuous_apply idx)) _) _
  have hC_compact : IsCompact C :=
    IsCompact.of_isClosed_subset hK_compact (hK_compact.isClosed.inter hC_closed)
      Set.inter_subset_left
  have hmem_C_of_feasible : ∀ z, GPFeasible d f z → gpObjective d f z ≤ M₀ →
      (fun (α : S) (i : Fin n) ↦ z α.1 i) ∈ C := by
    intro z hz hobj_le
    refine ⟨fun α _ i _ ↦ ?_, fun i ↦ ?_, fun α hα ↦ ?_⟩
    · dsimp [lo, hi]
      split_ifs with hαi
      · rw [(hz.2.1 α.1 α.2 i).mpr hαi]
        exact ⟨le_rfl, le_rfl⟩
      · exact ⟨hz_ge_δ z hz hobj_le α.1 α.2 i hαi,
          (Finset.single_le_sum (fun β hβ ↦ hz.1 β hβ i) α.2).trans (hz.2.2.1 i)⟩
    · rw [Finset.sum_coe_sort S (fun α ↦ z α i)]
      exact hz.2.2.1 i
    · exact hz.2.2.2 α hα
  have hC_nonempty : C.Nonempty :=
    ⟨fun α i ↦ z₀ α.1 i, hmem_C_of_feasible z₀ ⟨hz₀_nn, hz₀_zero, hz₀_ineq, hz₀_eq⟩ le_rfl⟩
  let objC : (S → Fin n → ℝ) → ℝ := fun y ↦
    ∑ α ∈ deltaLtSet d f,
      ((d - multiIndexNorm α : ℕ) : ℝ) *
        ((f.coeff α / (d : ℝ)) ^ d *
          ∏ i : Fin n, ((α i : ℝ) ^ α i /
            (if hα : α ∈ S then y ⟨α, hα⟩ i else 0) ^ α i)) ^
          (1 / ((d - multiIndexNorm α : ℕ) : ℝ))
  have hobjC_cont : ContinuousOn objC C := by
    refine continuousOn_finset_sum' (deltaLtSet d f) _ fun α hα ↦ ?_
    have hαS : α ∈ S := (mem_deltaLtSet_iff.mp hα).1
    let idxLt : S := ⟨α, hαS⟩
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const ?_ fun y hy ↦ ?_)
    · refine ContinuousOn.mul continuousOn_const
        (continuousOn_finset_prod' Finset.univ _ fun i _ ↦ ?_)
      simp_rw [dite_eq_left hαS]
      refine ContinuousOn.div continuousOn_const ?_ fun y hy ↦ ?_
      · exact (Continuous.pow ((continuous_apply i).comp
          (continuous_apply idxLt)) _).continuousOn
      · by_cases hαi : α i = 0
        · simp [hαi]
        · have hy_lo : lo idxLt i ≤ y idxLt i :=
            (hy.1 idxLt (Set.mem_univ _) i (Set.mem_univ _)).1
          have hlo_pos : 0 < lo idxLt i := by
            simp only [lo, idxLt, hαi, ↓reduceIte]
            exact hδ_pos α hαS i hαi
          exact pow_ne_zero _ (lt_of_lt_of_le hlo_pos hy_lo).ne'
    · right
      have hlt : multiIndexNorm α < d := (mem_deltaLtSet_iff.mp hα).2
      have hk_pos : (0 : ℝ) < ((d - multiIndexNorm α : ℕ) : ℝ) := by
        rw [Nat.cast_pos]
        omega
      exact one_div_nonneg.mpr hk_pos.le
  obtain ⟨y_star, hy_star_mem, hy_star_min⟩ := hC_compact.exists_isMinOn hC_nonempty hobjC_cont
  let z_star : (Fin n →₀ ℕ) → Fin n → ℝ := fun α i ↦
    if hα : α ∈ S then y_star ⟨α, hα⟩ i else 0
  have hz_star_feas : GPFeasible d f z_star := by
    refine ⟨fun α hα i ↦ ?_, fun α hα i ↦ ?_, fun i ↦ ?_, fun α hα ↦ ?_⟩
    · have hy_lo := (hy_star_mem.1 ⟨α, hα⟩ (Set.mem_univ _) i (Set.mem_univ _)).1
      have hlo_nn : 0 ≤ lo ⟨α, hα⟩ i := by
        dsimp [lo]
        split_ifs with hαi
        · exact le_rfl
        · exact (hδ_pos α hα i hαi).le
      dsimp only [z_star]
      rw [dite_eq_left hα]
      exact hlo_nn.trans hy_lo
    · have hy_mem := hy_star_mem.1 ⟨α, hα⟩ (Set.mem_univ _) i (Set.mem_univ _)
      dsimp only [z_star]
      rw [dite_eq_left hα]
      by_cases hαi : α i = 0
      · simp only [lo, hi, hαi, ↓reduceIte, Set.mem_Icc] at hy_mem
        exact ⟨fun _ ↦ hαi, fun _ ↦ le_antisymm hy_mem.2 hy_mem.1⟩
      · have hlo_pos : 0 < lo ⟨α, hα⟩ i := by
          simp only [lo, hαi, ↓reduceIte]
          exact hδ_pos α hα i hαi
        have hpos : 0 < y_star ⟨α, hα⟩ i := hlo_pos.trans_le hy_mem.1
        exact ⟨fun h ↦ absurd h hpos.ne', fun h ↦ absurd h hαi⟩
    · have hsum_eq : ∑ α ∈ S, z_star α i = ∑ α : S, y_star α i := by
        rw [← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp [z_star]
      rw [hsum_eq]
      exact hy_star_mem.2.1 i
    · have hαS : α ∈ S := (mem_deltaEqSet_iff.mp hα).1
      have hprod_eq : ∏ i : Fin n, (z_star α i / (α i : ℝ)) ^ α i =
          ∏ i : Fin n, (y_star ⟨α, hαS⟩ i / (α i : ℝ)) ^ α i := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [z_star, hαS]
      rw [hprod_eq]
      exact hy_star_mem.2.2 α hα
  have hobj_eq_objC : ∀ z, gpObjective d f z = objC (fun (α : S) (i : Fin n) ↦ z α.1 i) := by
    intro z
    rw [gpObjective_def]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hαS : α ∈ S := (mem_deltaLtSet_iff.mp hα).1
    simp [gpSummand_def, hαS]
  have hsub : (fun (α : S) (i : Fin n) ↦ z_star α.1 i) = y_star := by
    ext α i
    exact dite_eq_left α.2
  have hz_star_le : ∀ z, GPFeasible d f z → gpObjective d f z_star ≤ gpObjective d f z := by
    intro z hz
    by_cases hleM₀ : gpObjective d f z ≤ M₀
    · have hzC := hmem_C_of_feasible z hz hleM₀
      have hmin := hy_star_min hzC
      rw [hobj_eq_objC z_star, hobj_eq_objC z, hsub]
      exact hmin
    · push Not at hleM₀
      have h0C := hmem_C_of_feasible z₀ ⟨hz₀_nn, hz₀_zero, hz₀_ineq, hz₀_eq⟩ le_rfl
      have hmin0 := hy_star_min h0C
      rw [hobj_eq_objC z_star, hsub]
      exact le_trans hmin0 (by rw [← hobj_eq_objC z₀]; exact hleM₀.le)
  refine ⟨z_star, hz_star_feas, le_antisymm (sInf_le (Set.mem_image_of_mem _ hz_star_feas))
    (le_sInf ?_)⟩
  rintro y ⟨z, hz, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hz_star_le z hz)

/-- Whenever `{z | GPFeasible d f z}` is nonempty (for even `d ≥ 2` and `f.totalDegree ≤ d`),
`gpLowerBound d f` is a finite real value `r` such that `f - C r` is a sum of binomial squares. -/
theorem exists_gpLowerBound_eq_coe_of_nonempty {d : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    {f : MvPolynomial (Fin n) ℝ} (hf : f.totalDegree ≤ d)
    (hne : {z | GPFeasible d f z}.Nonempty) :
    ∃ r : ℝ, gpLowerBound d f = (r : EReal) ∧ IsSumOfBinomialSquares (f - C r) := by
  obtain ⟨z, hz, hrho⟩ := exists_isMinOn_gpFeasible hd hd_even f hne
  refine ⟨eval 0 f - gpObjective d f z, ?_, isSumOfBinomialSquares_of_gpFeasible hd hd_even hf hz⟩
  rw [gpLowerBound_def, hrho, ← EReal.coe_sub]

/-- For every real `r` with `(r : EReal) ≤ gpLowerBound d f`, the polynomial `f - C r` is a sum
of binomial squares (holding vacuously when infeasible, as `gpLowerBound d f = ⊥`). -/
theorem isSumOfBinomialSquares_sub_C_of_le_gpLowerBound {d : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    {f : MvPolynomial (Fin n) ℝ} (hf : f.totalDegree ≤ d) {r : ℝ}
    (hr : (r : EReal) ≤ gpLowerBound d f) :
    IsSumOfBinomialSquares (f - C r) := by
  by_cases hne : {z | GPFeasible d f z}.Nonempty
  · obtain ⟨r₀, hr₀_eq, hr₀_sobs⟩ := exists_gpLowerBound_eq_coe_of_nonempty hd hd_even hf hne
    rw [hr₀_eq, EReal.coe_le_coe_iff] at hr
    have hdiff : f - C r = (f - C r₀) + C (r₀ - r) := by
      rw [map_sub]
      ring
    rw [hdiff]
    exact hr₀_sobs.add (isSumOfBinomialSquares_C (sub_nonneg.mpr hr))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hrho_top : gpRho d f = ⊤ := by
      rw [gpRho_def, hne, Set.image_empty, sInf_empty]
    have hlb_bot : gpLowerBound d f = ⊥ := by
      rw [gpLowerBound_def, hrho_top, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
    rw [hlb_bot] at hr
    exact absurd hr (not_le_of_gt (EReal.bot_lt_coe r))

/-- Global lower-bound theorem: for every even integer `d ≥ 2`, polynomial `f` with
`f.totalDegree ≤ d`, and point `x : Fin n → ℝ`, `gpLowerBound d f ≤ ((eval x f : ℝ) : EReal)`. -/
theorem gpLowerBound_le_eval {d : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    {f : MvPolynomial (Fin n) ℝ} (hf : f.totalDegree ≤ d) (x : Fin n → ℝ) :
    gpLowerBound d f ≤ ((eval x f : ℝ) : EReal) := by
  by_cases hne : {z | GPFeasible d f z}.Nonempty
  · obtain ⟨r₀, hr₀_eq, hr₀_sobs⟩ := exists_gpLowerBound_eq_coe_of_nonempty hd hd_even hf hne
    rw [hr₀_eq, EReal.coe_le_coe_iff]
    have hev := hr₀_sobs.eval_nonneg x
    simp only [map_sub, eval_C, sub_nonneg] at hev
    exact hev
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hrho_top : gpRho d f = ⊤ := by
      rw [gpRho_def, hne, Set.image_empty, sInf_empty]
    have hlb_bot : gpLowerBound d f = ⊥ := by
      rw [gpLowerBound_def, hrho_top, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
    rw [hlb_bot]
    exact bot_le

end AttainmentAndLowerBound

section FeasibilityCriteria

variable {n : ℕ}

/-- The optimal value `gpRho d f` equals `⊤` if and only if the feasible set is empty (when `d`
is even). -/
theorem gpRho_eq_top_iff {d : ℕ} (hd_even : Even d) (f : MvPolynomial (Fin n) ℝ) :
    gpRho d f = ⊤ ↔ {z | GPFeasible d f z} = ∅ := by
  refine ⟨fun htop ↦ ?_, fun hempty ↦ by rw [gpRho_def, hempty, Set.image_empty, sInf_empty]⟩
  by_contra hne
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨r, _, hr_eq, _⟩ :=
    exists_coe_eq_sInf_image_of_nonneg ⟨z, hz⟩ (fun _ h ↦ gpObjective_nonneg hd_even f h)
  rw [← gpRho_def, htop] at hr_eq
  exact EReal.top_ne_coe r hr_eq

/-- The lower bound `gpLowerBound d f` equals `⊥` if and only if the feasible set is empty
(when `d` is even). -/
theorem gpLowerBound_eq_bot_iff {d : ℕ} (hd_even : Even d) (f : MvPolynomial (Fin n) ℝ) :
    gpLowerBound d f = ⊥ ↔ {z | GPFeasible d f z} = ∅ := by
  refine ⟨fun hbot ↦ ?_, fun hempty ↦ ?_⟩
  · by_contra hne
    obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨r, _, hr_eq, _⟩ :=
      exists_coe_eq_sInf_image_of_nonneg ⟨z, hz⟩ (fun _ h ↦ gpObjective_nonneg hd_even f h)
    have hrho_eq : gpRho d f = (r : EReal) := hr_eq
    rw [gpLowerBound_def, hrho_eq, ← EReal.coe_sub] at hbot
    exact EReal.coe_ne_bot _ hbot
  · rw [gpLowerBound_def, (gpRho_eq_top_iff hd_even f).mpr hempty,
      sub_eq_add_neg, EReal.neg_top, EReal.add_bot]

/-- Sufficient condition for feasibility of the unconstrained geometric program: if
`deltaEqSet d f = ∅` and `0 < diagCoeff f d i` for all `i : Fin n`, then the feasible set is
nonempty. -/
theorem gpFeasible_nonempty_of_deltaEqSet_empty {d : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (heq : deltaEqSet d f = ∅) (hdiag : ∀ i : Fin n, 0 < diagCoeff f d i) :
    {z | GPFeasible d f z}.Nonempty := by
  let M : ℕ := (deltaSet d f).card + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let z : (Fin n →₀ ℕ) → Fin n → ℝ := fun α i ↦
    if α i = 0 then 0 else diagCoeff f d i / (M : ℝ)
  refine ⟨z, fun α _ i ↦ ?_, fun α _ i ↦ ?_, fun i ↦ ?_, fun α hα ↦ ?_⟩
  · dsimp [z]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hdiag i).le hM_pos.le
  · dsimp [z]
    split_ifs with hαi
    · simp [hαi]
    · exact ⟨fun h ↦ absurd h (div_pos (hdiag i) hM_pos).ne', fun h ↦ absurd h hαi⟩
  · have hterm : ∀ α ∈ deltaSet d f, z α i ≤ diagCoeff f d i / (M : ℝ) := by
      intro α _
      dsimp [z]
      split_ifs
      · exact div_nonneg (hdiag i).le hM_pos.le
      · exact le_rfl
    calc ∑ α ∈ deltaSet d f, z α i
        ≤ ∑ _α ∈ deltaSet d f, (diagCoeff f d i / (M : ℝ)) := Finset.sum_le_sum hterm
      _ = ((deltaSet d f).card : ℝ) * (diagCoeff f d i / (M : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (diagCoeff f d i / (M : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (hdiag i).le hM_pos.le)
          exact Nat.cast_le.mpr (Nat.le_succ _)
      _ = diagCoeff f d i := mul_div_cancel₀ _ hM_pos.ne'
  · rw [heq] at hα
    exact absurd hα (Finset.notMem_empty α)

/-- Counterexample showing non-necessity of `deltaEqSet d f = ∅`: for `n = 2`, `d = 2`, and
`f = X 0 ^ 2 + X 1 ^ 2 + 2 * X 0 * X 1`, we have `deltaEqSet 2 f ≠ ∅` (containing `(1, 1)`) while
the feasible set of the unconstrained geometric program is nonempty. -/
theorem exists_deltaEqSet_nonempty_and_gpFeasible_nonempty :
    ∃ (f : MvPolynomial (Fin 2) ℝ),
      f.totalDegree ≤ 2 ∧ (deltaEqSet 2 f).Nonempty ∧ {z | GPFeasible 2 f z}.Nonempty := by
  let f : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2 + C 2 * (X 0 * X 1)
  let α : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hα0 : α 0 = 1 := by simp [α]
  have hα1 : α 1 = 1 := by simp [α]
  have hnorm : multiIndexNorm α = 2 := by
    rw [multiIndexNorm_eq_sum, Fin.sum_univ_two, hα0, hα1]
  have hmono_α : monomial α (1 : ℝ) = X 0 * X 1 := by
    rw [← pow_one (X 0), ← pow_one (X 1), X_pow_eq_monomial, X_pow_eq_monomial,
      monomial_mul_monomial, mul_one]
  have hf_eq : f = monomial (Finsupp.single 0 2) 1 + monomial (Finsupp.single 1 2) 1 +
      monomial α 2 := by
    simp only [f, ← X_pow_eq_monomial, ← hmono_α, C_mul_monomial, mul_one]
  have hcoeff_α : f.coeff α = 2 := by
    have h0 : Finsupp.single (0 : Fin 2) 2 ≠ α := fun h ↦ by
      have := DFunLike.congr_fun h 1
      simp [α] at this
    have h1 : Finsupp.single (1 : Fin 2) 2 ≠ α := fun h ↦ by
      have := DFunLike.congr_fun h 0
      simp [α] at this
    simp [hf_eq, h0, h1]
  have hnsq_α : ¬ IsSquare (C (f.coeff α) * monomial α 1 : MvPolynomial (Fin 2) ℝ) := by
    rintro ⟨h, hh⟩
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    have hev := congrArg (eval x) hh
    rw [map_mul, map_mul, eval_C, eval_monomial, one_mul,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, hα0, hα1, hcoeff_α] at hev
    have hx0 : x 0 = 1 := rfl
    have hx1 : x 1 = -1 := rfl
    rw [hx0, hx1] at hev
    have hsq_nn : 0 ≤ eval x h * eval x h := mul_self_nonneg _
    linarith
  have hα_mem_delta : α ∈ deltaSet 2 f := by
    rw [mem_deltaSet_iff, mem_omegaSet_iff]
    refine ⟨⟨by rw [hcoeff_α]; norm_num, hnorm.le, fun h ↦ by
      have := DFunLike.congr_fun h 0
      simp [hα0] at this, fun i hi ↦ ?_⟩, hnsq_α⟩
    fin_cases i
    · have := DFunLike.congr_fun hi 1
      simp [hα1] at this
    · have := DFunLike.congr_fun hi 0
      simp [hα0] at this
  have hdelta_eq : deltaSet 2 f = {α} := by
    ext β
    rw [Finset.mem_singleton]
    refine ⟨fun hβ ↦ ?_, fun h ↦ h ▸ hα_mem_delta⟩
    obtain ⟨hmem_om, _⟩ := mem_deltaSet_iff.mp hβ
    obtain ⟨hcoeff_ne, _, hne0, hnpure⟩ := mem_omegaSet_iff.mp hmem_om
    have hsupp : β ∈ f.support := mem_support_iff.mpr hcoeff_ne
    have hsub : f.support ⊆ {Finsupp.single 0 2, Finsupp.single 1 2, α} := by
      rw [hf_eq]
      exact support_add.trans (Finset.union_subset
        (support_add.trans (Finset.union_subset
          (support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp)))
          (support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp)))))
        (support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp))))
    have hmem := hsub hsupp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact absurd rfl (hnpure 0)
    · exact absurd rfl (hnpure 1)
    · rfl
  have hdeg_le : f.totalDegree ≤ 2 := by
    dsimp only [f]
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · exact (totalDegree_pow _ 2).trans (by simp)
    · exact (totalDegree_pow _ 2).trans (by simp)
    · exact (totalDegree_mul _ _).trans (by
        have hC0 : (C (2 : ℝ) : MvPolynomial (Fin 2) ℝ).totalDegree = 0 := totalDegree_C 2
        have hX01 : ((X 0 : MvPolynomial (Fin 2) ℝ) * X 1).totalDegree ≤ 2 :=
          (totalDegree_mul _ _).trans (by simp)
        omega)
  refine ⟨f, hdeg_le, ⟨α, mem_deltaEqSet_iff.mpr ⟨hα_mem_delta, hnorm⟩⟩, ?_⟩
  let z : (Fin 2 →₀ ℕ) → Fin 2 → ℝ := fun _ _ ↦ 1
  refine ⟨z, fun β _ i ↦ by norm_num [z], fun β hβ i ↦ ?_, fun i ↦ ?_, fun β hβ ↦ ?_⟩
  · rw [hdelta_eq, Finset.mem_singleton] at hβ
    subst hβ
    fin_cases i <;> simp [z, hα0, hα1]
  · rw [hdelta_eq, Finset.sum_singleton]
    have hdiag_i : diagCoeff f 2 i = 1 := by
      fin_cases i
      · have h1 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 2 := fun h ↦ by
          have := DFunLike.congr_fun h 0
          simp at this
        have h2 : α ≠ Finsupp.single 0 2 := fun h ↦ by
          have := DFunLike.congr_fun h 1
          simp [α] at this
        simp [hf_eq, h1, h2]
      · have h0 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 2 := fun h ↦ by
          have := DFunLike.congr_fun h 0
          simp at this
        have h2 : α ≠ Finsupp.single 1 2 := fun h ↦ by
          have := DFunLike.congr_fun h 0
          simp [α] at this
        simp [hf_eq, h0, h2]
    rw [hdiag_i]
  · have hβ_eq : β = α := by
      rw [mem_deltaEqSet_iff, hdelta_eq, Finset.mem_singleton] at hβ
      exact hβ.1
    subst hβ_eq
    rw [Fin.prod_univ_two, hα0, hα1, hcoeff_α]
    norm_num [z]

/-- Strict-degree dichotomy (`deg f < d`) for even `d`: either `deltaSet d f = ∅` and
`gpLowerBound d f = ((eval 0 f : ℝ) : EReal)`, or `(deltaSet d f).Nonempty` and
`gpLowerBound d f = ⊥`. -/
theorem gpLowerBound_of_totalDegree_lt {d : ℕ} (hd_even : Even d)
    {f : MvPolynomial (Fin n) ℝ} (hf : f.totalDegree < d) :
    (deltaSet d f = ∅ ∧ gpLowerBound d f = ((eval 0 f : ℝ) : EReal)) ∨
      ((deltaSet d f).Nonempty ∧ gpLowerBound d f = ⊥) := by
  have hdiag0 : ∀ i : Fin n, diagCoeff f d i = 0 := by
    intro i
    by_contra hne0
    have hmem : pureDegIndex d i ∈ f.support := mem_support_iff.mpr hne0
    have hle := mem_support_multiIndexNorm_le hmem
    rw [multiIndexNorm_pureDegIndex] at hle
    omega
  by_cases hdelta : deltaSet d f = ∅
  · left
    refine ⟨hdelta, ?_⟩
    have hlt_empty : deltaLtSet d f = ∅ := by
      ext α
      simp [deltaLtSet_def, hdelta]
    have heq_empty : deltaEqSet d f = ∅ := by
      ext α
      simp [deltaEqSet_def, hdelta]
    have hfeas0 : GPFeasible d f 0 := by
      refine ⟨fun α hα ↦ ?_, fun α hα ↦ ?_, fun i ↦ ?_, fun α hα ↦ ?_⟩
      · rw [hdelta] at hα; exact absurd hα (Finset.notMem_empty α)
      · rw [hdelta] at hα; exact absurd hα (Finset.notMem_empty α)
      · simp only [hdelta, Finset.sum_empty]
        rw [hdiag0 i]
      · rw [heq_empty] at hα; exact absurd hα (Finset.notMem_empty α)
    have hobj0 : ∀ z, gpObjective d f z = 0 := by
      intro z
      simp [gpObjective_def, hlt_empty]
    have hrho0 : gpRho d f = 0 := by
      rw [gpRho_def]
      refine le_antisymm ?_ (le_sInf ?_)
      · have hmem0 : (gpObjective d f 0 : EReal) ∈
            (fun z ↦ (gpObjective d f z : EReal)) '' {z | GPFeasible d f z} :=
          ⟨0, hfeas0, rfl⟩
        simpa [hobj0 0] using sInf_le hmem0
      · rintro y ⟨z, _, rfl⟩
        simp [hobj0 z]
    rw [gpLowerBound_def, hrho0, sub_zero]
  · right
    obtain ⟨α, hα⟩ := Finset.nonempty_iff_ne_empty.mpr hdelta
    refine ⟨⟨α, hα⟩, (gpLowerBound_eq_bot_iff hd_even f).mpr ?_⟩
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hz
    have hne0 := ne_zero_of_mem_deltaSet hα
    obtain ⟨i, hi⟩ : ∃ i : Fin n, α i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne0 (Finsupp.ext hall)
    have hle0 : z α i ≤ 0 := by
      calc z α i ≤ ∑ β ∈ deltaSet d f, z β i :=
            Finset.single_le_sum (fun β hβ ↦ hz.1 β hβ i) hα
        _ ≤ diagCoeff f d i := hz.2.2.1 i
        _ = 0 := hdiag0 i
    have hz0 : z α i = 0 := le_antisymm hle0 (hz.1 α hα i)
    exact hi ((hz.2.1 α hα i).mp hz0)

/-- When the geometric-program condition `∀ i, 0 < diagCoeff f d i ∨
(diagCoeff f d i = 0 ∧ ∀ α ∈ deltaSet d f, α i = 0)` holds, the inequality constraints of
`GPFeasible d f z` are equivalent to posynomial inequalities with strictly positive coefficients;
in all remaining cases, the feasible set is empty. -/
theorem gpFeasible_posynomial_or_empty (d : ℕ) (f : MvPolynomial (Fin n) ℝ) :
    ((∀ i : Fin n, 0 < diagCoeff f d i ∨ (diagCoeff f d i = 0 ∧ ∀ α ∈ deltaSet d f, α i = 0)) ∧
      ∀ z : (Fin n →₀ ℕ) → Fin n → ℝ,
        (∀ α ∈ deltaSet d f, ∀ i : Fin n, 0 ≤ z α i) →
        (∀ α ∈ deltaSet d f, ∀ i : Fin n, z α i = 0 ↔ α i = 0) →
        ((∀ i : Fin n, ∑ α ∈ deltaSet d f, z α i ≤ diagCoeff f d i) ↔
          ∀ i : Fin n, ∀ _ : 0 < diagCoeff f d i,
            ∑ α ∈ deltaSet d f, (1 / diagCoeff f d i) * z α i ≤ 1)) ∨
    {z | GPFeasible d f z} = ∅ := by
  by_cases hgp : ∀ i : Fin n,
      0 < diagCoeff f d i ∨ (diagCoeff f d i = 0 ∧ ∀ α ∈ deltaSet d f, α i = 0)
  · left
    refine ⟨hgp, fun z hz_nn hz_zero ↦ ?_⟩
    refine ⟨fun hineq i hpos ↦ ?_, fun hpos_ineq i ↦ ?_⟩
    · rw [← Finset.mul_sum, one_div, inv_mul_le_iff₀ hpos, mul_one]
      exact hineq i
    · rcases hgp i with hpos | ⟨h0, hall0⟩
      · have h := hpos_ineq i hpos
        rwa [← Finset.mul_sum, one_div, inv_mul_le_iff₀ hpos, mul_one] at h
      · rw [h0]
        refine Finset.sum_nonpos fun α hα ↦ ?_
        rw [(hz_zero α hα i).mpr (hall0 α hα)]
  · right
    push Not at hgp
    obtain ⟨i, hnot⟩ := hgp
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hz
    rcases lt_trichotomy (diagCoeff f d i) 0 with hlt | heq | hgt
    · have hsum_nn : 0 ≤ ∑ α ∈ deltaSet d f, z α i :=
        Finset.sum_nonneg fun α hα ↦ hz.1 α hα i
      linarith [hz.2.2.1 i]
    · obtain ⟨α, hα, hαi⟩ := hnot.2 heq
      have hle0 : z α i ≤ 0 := by
        calc z α i ≤ ∑ β ∈ deltaSet d f, z β i :=
              Finset.single_le_sum (fun β hβ ↦ hz.1 β hβ i) hα
          _ ≤ diagCoeff f d i := hz.2.2.1 i
          _ = 0 := heq
      have hz0 : z α i = 0 := le_antisymm hle0 (hz.1 α hα i)
      exact hαi ((hz.2.1 α hα i).mp hz0)
    · linarith [hnot.1]

end FeasibilityCriteria

end Papers.arxiv_2510_03105
