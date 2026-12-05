module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup B. Dixit, Sushant Kala, "A p-adic
   criterion for Lehmer's conjecture", arXiv:2507.20141, https://arxiv.org/abs/2507.20141.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Height.LehmerConjecture
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2507_20141.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Papers.arxiv_2507_20141.ArchimedeanDiscriminant
import Papers.arxiv_2507_20141.DiscriminantBound
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Single-Local-Field Height Lower Bounds and Lehmer Criteria

This module establishes the single-local-field height lower bounds and Lehmer-type criteria from
Section 1 and Section 3 of Anup B. Dixit and Sushant Kala, *A $p$-adic criterion for Lehmer's
conjecture* (`arXiv:2507.20141`), together with explicit intended-domain non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2507_20141.natDegree_mul_absLogHeight₁_ge_single` and
  `Papers.arxiv_2507_20141.natDegree_mul_absLogHeight₁_ge_single_O`: Equation (6), giving an
  explicit lower bound for `deg(α) * h(α)` in terms of `|S_K(α)|` and `[K : ℚ_p]`.
* `Papers.arxiv_2507_20141.singleLocalFieldError`,
  `Papers.arxiv_2507_20141.tendsto_singleLocalFieldError`,
  `Papers.arxiv_2507_20141.absLogHeight₁_ge_single`, and
  `Papers.arxiv_2507_20141.absLogHeight₁_ge_single_asymptotic`: Theorem `\ref{Main Theorem}`.
* `Papers.arxiv_2507_20141.propTwoSet`, `Papers.arxiv_2507_20141.zero_notMem_propTwoSet`,
  `Papers.arxiv_2507_20141.absLogHeight₁_ge_of_mem_propTwoSet`, and
  `Papers.arxiv_2507_20141.lehmerConjectureOn_propTwoSet`: Proposition `\ref{Main Theorem 2}`.
* `Papers.arxiv_2507_20141.corOneSet`,
  `Papers.arxiv_2507_20141.two_fifths_le_cubic_log_sub_div`,
  `Papers.arxiv_2507_20141.natDegree_mul_absLogHeight₁_ge_corOneSet`,
  `Papers.arxiv_2507_20141.two_fifths_log_sub_le_natDegree_mul_absLogHeight₁`,
  `Papers.arxiv_2507_20141.tendsto_natDegree_mul_absLogHeight₁_corOneSet`, and
  `Papers.arxiv_2507_20141.lehmerConjectureOn_corOneSet`: Corollary `\ref{corollary I}` and
  Equation `\eqref{equation-1}`.
* `Papers.arxiv_2507_20141.exists_mem_corOneSet_ne_zero`,
  `Papers.arxiv_2507_20141.exists_mem_propTwoSet_ne_zero`, and
  `Papers.arxiv_2507_20141.nonempty_propTwoSet_small_c`: non-vacuity witnesses of degree `64`
  for `p = 2`, `K = ℚ_[2]`.

## Source correspondence

* Section 1 (`p-adic.tex`, lines 168–194): Theorem
  `\ref{Main Theorem}`, Proposition `\ref{Main Theorem 2}`, and Corollary `\ref{corollary I}`.
* Section 3 (`p-adic.tex`, lines 378–420): Equation
  `\eqref{lower bound on height}` and Equation `\eqref{equation-1}`.

## Formalization Notes

None for the single-local-field results formalized in this module.
-/

public section
noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2507_20141

section MainTheoremOne

/-- Explicit `o_d(1)` error term in the single-local-field height lower bound:
`-((log q / (2 * n_K) + log d / 2) / d)`. -/
def singleLocalFieldError (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K]
    (d : ℕ) : ℝ :=
  -((Real.log (localResidueCard p K : ℝ) / (2 * (localDegree p K : ℝ)) +
    Real.log (d : ℝ) / 2) / (d : ℝ))

/-- Unfolding lemma for `singleLocalFieldError`. -/
theorem singleLocalFieldError_def (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K]
    (d : ℕ) :
    singleLocalFieldError p K d =
      -((Real.log (localResidueCard p K : ℝ) / (2 * (localDegree p K : ℝ)) +
        Real.log (d : ℝ) / 2) / (d : ℝ)) := by
  rfl

/-- The error term `singleLocalFieldError p K d` tends to `0` as `d → ∞`. -/
theorem tendsto_singleLocalFieldError (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K] :
    Filter.Tendsto (singleLocalFieldError p K) Filter.atTop (nhds 0) := by
  let c : ℝ := Real.log (localResidueCard p K : ℝ) / (2 * (localDegree p K : ℝ))
  have hc : Filter.Tendsto (fun d : ℕ ↦ c / (d : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl :
      Filter.Tendsto (fun d : ℕ ↦ (Real.log (d : ℝ) / (d : ℝ)) / 2) Filter.atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
    simpa [Real.rpow_one] using (h.comp tendsto_natCast_atTop_atTop).div_const 2
  have hsum :
      Filter.Tendsto (fun d : ℕ ↦ -(c / (d : ℝ) + (Real.log (d : ℝ) / (d : ℝ)) / 2))
        Filter.atTop (nhds 0) := by
    simpa using (hc.add hl).neg
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [singleLocalFieldError_def]
  change -(c / (d : ℝ) + Real.log (d : ℝ) / (d : ℝ) / 2) =
    -((c + Real.log (d : ℝ) / 2) / (d : ℝ))
  field_simp [hd0]

variable {Kbar : Type*} [Field Kbar] [CharZero Kbar] [IsAlgClosed Kbar]
variable (p : ℕ) [Fact p.Prime] (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])

/-- Lower bound on `deg(α) * h(α)` for an algebraic element `α : Kbar` of degree `d` in terms of
a finite extension `K / ℚ_[p]`:
`s ^ 2 / (2 * n_K * d) * (log q / (q + 1)) - log q / (2 * n_K) - log d / 2 ≤ d * h(α)`. -/
theorem natDegree_mul_absLogHeight₁_ge_single
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K]
    {α : Kbar} (hα : IsAlgebraic ℚ α) :
    ((inLocalFieldSet p ip K α).card : ℝ) ^ 2 /
        (2 * (localDegree p K : ℝ) * ((minpoly ℚ α).natDegree : ℝ)) *
        (Real.log (localResidueCard p K : ℝ) / ((localResidueCard p K : ℝ) + 1)) -
      Real.log (localResidueCard p K : ℝ) / (2 * (localDegree p K : ℝ)) -
      Real.log ((minpoly ℚ α).natDegree : ℝ) / 2 ≤
      ((minpoly ℚ α).natDegree : ℝ) * NumberField.absLogHeight₁ α := by
  let d : ℕ := (minpoly ℚ α).natDegree
  let s : ℝ := ((inLocalFieldSet p ip K α).card : ℝ)
  let q : ℝ := (localResidueCard p K : ℝ)
  let nK : ℝ := (localDegree p K : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast minpoly.natDegree_pos hα.isIntegral
  have hnK_pos : 0 < nK := Nat.cast_pos.mpr (localDegree_pos p K)
  have hlogp : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hval := padicValInt_discr_primitiveMinpoly_ge_single_natDegree p ip K hα
  have hratio : Real.log (p : ℝ) / (localRamificationIndex p K : ℝ) = Real.log q / nK :=
    (log_localResidueCard_div_localDegree p K).symm
  have hlog_abs :
      (s ^ 2 / (q + 1) - (d : ℝ)) * (Real.log q / nK) ≤
        Real.log |((TauCeti.primitiveMinpoly α).discr : ℝ)| := by
    rw [← hratio, show (s ^ 2 / (q + 1) - (d : ℝ)) *
        (Real.log (p : ℝ) / (localRamificationIndex p K : ℝ)) =
        (s ^ 2 / (q + 1) - (d : ℝ)) / (localRamificationIndex p K : ℝ) *
          Real.log (p : ℝ) by ring]
    exact (mul_le_mul_of_nonneg_right hval hlogp).trans
      (padicValInt_mul_log_le_log_abs p (discr_primitiveMinpoly_ne_zero hα))
  have hmahler := natDegree_mul_absLogHeight₁_ge_of_discr hα
  have hdiv := div_le_div_of_nonneg_right hlog_abs (show 0 ≤ 2 * (d : ℝ) by positivity)
  have hid :
      ((s ^ 2 / (q + 1) - (d : ℝ)) * (Real.log q / nK)) / (2 * (d : ℝ)) =
        s ^ 2 / (2 * nK * (d : ℝ)) * (Real.log q / (q + 1)) - Real.log q / (2 * nK) := by
    field_simp [hd_pos.ne', hnK_pos.ne']
  change s ^ 2 / (2 * nK * (d : ℝ)) * (Real.log q / (q + 1)) - Real.log q / (2 * nK) -
      Real.log (d : ℝ) / 2 ≤ (d : ℝ) * NumberField.absLogHeight₁ α
  linarith

/-- Explicit-constant error form of the single-local-field height lower bound on `d * h(α)` with
`|E| ≤ 1 / 2`. -/
theorem natDegree_mul_absLogHeight₁_ge_single_O
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K]
    {α : Kbar} (hα : IsAlgebraic ℚ α) :
    ∃ E : ℝ, |E| ≤ 1 / 2 ∧
      ((inLocalFieldSet p ip K α).card : ℝ) ^ 2 /
          (2 * (localDegree p K : ℝ) * ((minpoly ℚ α).natDegree : ℝ)) *
          (Real.log (localResidueCard p K : ℝ) / ((localResidueCard p K : ℝ) + 1)) +
        E * (Real.log (localResidueCard p K : ℝ) / (localDegree p K : ℝ)) -
        Real.log ((minpoly ℚ α).natDegree : ℝ) / 2 ≤
        ((minpoly ℚ α).natDegree : ℝ) * NumberField.absLogHeight₁ α := by
  refine ⟨-(1 / 2 : ℝ), by norm_num, ?_⟩
  have h := natDegree_mul_absLogHeight₁_ge_single p ip K hα
  have heq :
      -(1 / 2 : ℝ) * (Real.log (localResidueCard p K : ℝ) / (localDegree p K : ℝ)) =
        -(Real.log (localResidueCard p K : ℝ) / (2 * (localDegree p K : ℝ))) := by ring
  linarith

/-- Explicit single-local-field height lower bound: for every algebraic element `α : Kbar` of
degree `d`,
`1 / (2 * n_K) * (|S_K(α)| / d) ^ 2 * (log q / (q + 1)) + singleLocalFieldError p K d ≤ h(α)`. -/
theorem absLogHeight₁_ge_single
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K]
    {α : Kbar} (hα : IsAlgebraic ℚ α) :
    1 / (2 * (localDegree p K : ℝ)) *
        (((inLocalFieldSet p ip K α).card : ℝ) / ((minpoly ℚ α).natDegree : ℝ)) ^ 2 *
        (Real.log (localResidueCard p K : ℝ) / ((localResidueCard p K : ℝ) + 1)) +
      singleLocalFieldError p K (minpoly ℚ α).natDegree ≤ NumberField.absLogHeight₁ α := by
  have hd_pos : (0 : ℝ) < ((minpoly ℚ α).natDegree : ℝ) := by
    exact_mod_cast minpoly.natDegree_pos hα.isIntegral
  have hnK_pos : (0 : ℝ) < (localDegree p K : ℝ) := Nat.cast_pos.mpr (localDegree_pos p K)
  have hmul := div_le_div_of_nonneg_right
    (natDegree_mul_absLogHeight₁_ge_single p ip K hα) hd_pos.le
  have hrhs : (((minpoly ℚ α).natDegree : ℝ) * NumberField.absLogHeight₁ α) /
      ((minpoly ℚ α).natDegree : ℝ) = NumberField.absLogHeight₁ α :=
    mul_div_cancel_left₀ _ hd_pos.ne'
  refine le_trans (le_of_eq ?_) (hmul.trans_eq hrhs)
  rw [singleLocalFieldError_def]
  field_simp [hd_pos.ne', hnK_pos.ne']
  ring

/-- Asymptotic single-local-field height lower bound: there exists `o : ℕ → ℝ` tending to `0` as
`d → ∞` such that for all algebraic `α : Kbar`,
`1 / (2 * n_K) * (|S_K(α)| / d) ^ 2 * (log q / (q + 1)) + o d ≤ h(α)`. -/
theorem absLogHeight₁_ge_single_asymptotic
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K] :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ {α : Kbar}, IsAlgebraic ℚ α →
        1 / (2 * (localDegree p K : ℝ)) *
            (((inLocalFieldSet p ip K α).card : ℝ) / ((minpoly ℚ α).natDegree : ℝ)) ^ 2 *
            (Real.log (localResidueCard p K : ℝ) / ((localResidueCard p K : ℝ) + 1)) +
          o (minpoly ℚ α).natDegree ≤ NumberField.absLogHeight₁ α :=
  ⟨singleLocalFieldError p K, tendsto_singleLocalFieldError p K,
    fun hα ↦ absLogHeight₁_ge_single p ip K hα⟩

end MainTheoremOne

section PropositionTwo

section PropTwoDefs

variable {Kbar : Type*} [Field Kbar] [CharZero Kbar]
variable (p : ℕ) [Fact p.Prime] (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])

/-- The set of non-torsion algebraic elements `α` satisfying the square-root local-conjugate
density condition with parameter `c`:
`|S_K(α)| ≥ √((2 * (q + 1) * n_K / log q) * d * (c + log(q * d) / 2))`. -/
def propTwoSet (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K]
    (c : ℝ) : Set Kbar :=
  {α : Kbar | IsAlgebraic ℚ α ∧ ¬IsOfFinOrder α ∧
    Real.sqrt ((2 * ((localResidueCard p K : ℝ) + 1) * (localDegree p K : ℝ) /
      Real.log (localResidueCard p K : ℝ)) * ((minpoly ℚ α).natDegree : ℝ) *
      (c + Real.log ((localResidueCard p K : ℝ) *
        ((minpoly ℚ α).natDegree : ℝ)) / 2)) ≤
      ((inLocalFieldSet p ip K α).card : ℝ)}

/-- Unfolding lemma for `propTwoSet`. -/
theorem propTwoSet_def (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [FiniteDimensional ℚ_[p] K] (c : ℝ) :
    propTwoSet p ip K c =
      {α : Kbar | IsAlgebraic ℚ α ∧ ¬IsOfFinOrder α ∧
        Real.sqrt ((2 * ((localResidueCard p K : ℝ) + 1) * (localDegree p K : ℝ) /
          Real.log (localResidueCard p K : ℝ)) * ((minpoly ℚ α).natDegree : ℝ) *
          (c + Real.log ((localResidueCard p K : ℝ) *
            ((minpoly ℚ α).natDegree : ℝ)) / 2)) ≤
          ((inLocalFieldSet p ip K α).card : ℝ)} := by
  rfl

/-- Membership characterization for `propTwoSet`. -/
@[simp]
theorem mem_propTwoSet_iff (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [FiniteDimensional ℚ_[p] K] (c : ℝ) (α : Kbar) :
    α ∈ propTwoSet p ip K c ↔
      IsAlgebraic ℚ α ∧ ¬IsOfFinOrder α ∧
      Real.sqrt ((2 * ((localResidueCard p K : ℝ) + 1) * (localDegree p K : ℝ) /
        Real.log (localResidueCard p K : ℝ)) * ((minpoly ℚ α).natDegree : ℝ) *
        (c + Real.log ((localResidueCard p K : ℝ) *
          ((minpoly ℚ α).natDegree : ℝ)) / 2)) ≤
        ((inLocalFieldSet p ip K α).card : ℝ) := by
  rfl

/-- For `0 < c`, `0` does not belong to `propTwoSet p ip K c`. -/
theorem zero_notMem_propTwoSet (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [FiniteDimensional ℚ_[p] K] {c : ℝ} (hc : 0 < c) :
    (0 : Kbar) ∉ propTwoSet p ip K c := by
  intro hmem
  have hsqrt := ((mem_propTwoSet_iff p ip K c 0).mp hmem).2.2
  have hdeg : (minpoly ℚ (0 : Kbar)).natDegree = 1 := by
    rw [minpoly.zero, Polynomial.natDegree_X]
  have hcard_nat : (inLocalFieldSet p ip K (0 : Kbar)).card ≤ 1 := by
    calc (inLocalFieldSet p ip K (0 : Kbar)).card
        ≤ (conjugateSet (0 : Kbar)).card := Finset.card_le_card (inLocalFieldSet_subset p ip K 0)
      _ ≤ Multiset.card ((minpoly ℚ (0 : Kbar)).aroots Kbar) := by
          rw [conjugateSet_def]; exact @Multiset.toFinset_card_le Kbar (Classical.decEq Kbar) _
      _ ≤ (minpoly ℚ (0 : Kbar)).natDegree := Polynomial.card_roots_map_le_natDegree _
      _ = 1 := hdeg
  have hcard : ((inLocalFieldSet p ip K (0 : Kbar)).card : ℝ) ≤ 1 := by exact_mod_cast hcard_nat
  have hq : (2 : ℝ) ≤ (localResidueCard p K : ℝ) := by
    exact_mod_cast two_le_localResidueCard p K
  have hlogq : 0 < Real.log (localResidueCard p K : ℝ) := Real.log_pos (by linarith)
  have hnK : (1 : ℝ) ≤ (localDegree p K : ℝ) := by exact_mod_cast localDegree_pos p K
  have hrad_gt : (1 : ℝ) <
      (2 * ((localResidueCard p K : ℝ) + 1) * (localDegree p K : ℝ) /
        Real.log (localResidueCard p K : ℝ)) * ((minpoly ℚ (0 : Kbar)).natDegree : ℝ) *
        (c + Real.log ((localResidueCard p K : ℝ) *
          ((minpoly ℚ (0 : Kbar)).natDegree : ℝ)) / 2) := by
    rw [hdeg, Nat.cast_one, mul_one, mul_one]
    have hlog_half :
        ((localResidueCard p K : ℝ) + 1) * (localDegree p K : ℝ) =
          (2 * ((localResidueCard p K : ℝ) + 1) * (localDegree p K : ℝ) /
            Real.log (localResidueCard p K : ℝ)) * (Real.log (localResidueCard p K : ℝ) / 2) := by
      field_simp [hlogq.ne']
    have hlt := mul_lt_mul_of_pos_left
      (show Real.log (localResidueCard p K : ℝ) / 2 <
          c + Real.log (localResidueCard p K : ℝ) / 2 by linarith)
      (show 0 < 2 * ((localResidueCard p K : ℝ) + 1) * (localDegree p K : ℝ) /
        Real.log (localResidueCard p K : ℝ) by positivity)
    nlinarith
  have hsqrt_gt : (1 : ℝ) < Real.sqrt
      ((2 * ((localResidueCard p K : ℝ) + 1) * (localDegree p K : ℝ) /
        Real.log (localResidueCard p K : ℝ)) * ((minpoly ℚ (0 : Kbar)).natDegree : ℝ) *
        (c + Real.log ((localResidueCard p K : ℝ) *
          ((minpoly ℚ (0 : Kbar)).natDegree : ℝ)) / 2)) :=
    Real.lt_sqrt_of_sq_lt (by simpa using hrad_gt)
  linarith

end PropTwoDefs

variable {Kbar : Type*} [Field Kbar] [CharZero Kbar] [IsAlgClosed Kbar]
variable (p : ℕ) [Fact p.Prime] (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])

/-- Explicit height lower bound on `propTwoSet`: for `0 < c`, every `α ∈ propTwoSet p ip K c`
is nonzero and satisfies `c / deg(α) ≤ absLogHeight₁ α`. -/
theorem absLogHeight₁_ge_of_mem_propTwoSet
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K]
    {c : ℝ} (hc : 0 < c) {α : Kbar} (hα : α ∈ propTwoSet p ip K c) :
    α ≠ 0 ∧ c / ((minpoly ℚ α).natDegree : ℝ) ≤ NumberField.absLogHeight₁ α := by
  have hα0 : α ≠ 0 := by rintro rfl; exact zero_notMem_propTwoSet p ip K hc hα
  refine ⟨hα0, ?_⟩
  obtain ⟨halg, _, hsqrt⟩ := (mem_propTwoSet_iff p ip K c α).mp hα
  let d : ℕ := (minpoly ℚ α).natDegree
  let q : ℝ := (localResidueCard p K : ℝ)
  let nK : ℝ := (localDegree p K : ℝ)
  let s : ℝ := ((inLocalFieldSet p ip K α).card : ℝ)
  have hd_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast minpoly.natDegree_pos halg.isIntegral
  have hq_ge : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr (two_le_localResidueCard p K)
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have hnK_ge : (1 : ℝ) ≤ nK := Nat.one_le_cast.mpr (localDegree_pos p K)
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd_one
  have hlogqd : Real.log (q * (d : ℝ)) = Real.log q + Real.log (d : ℝ) :=
    Real.log_mul (by linarith) (by linarith)
  have hrad_nonneg :
      0 ≤ (2 * (q + 1) * nK / Real.log q) * (d : ℝ) * (c + Real.log (q * (d : ℝ)) / 2) := by
    have : 0 ≤ c + Real.log (q * (d : ℝ)) / 2 := by rw [hlogqd]; linarith
    positivity
  have hs_sq :
      (2 * (q + 1) * nK / Real.log q) * (d : ℝ) * (c + Real.log (q * (d : ℝ)) / 2) ≤ s ^ 2 := by
    have h0 : 0 ≤ Real.sqrt ((2 * (q + 1) * nK / Real.log q) * (d : ℝ) *
        (c + Real.log (q * (d : ℝ)) / 2)) := Real.sqrt_nonneg _
    nlinarith [Real.sq_sqrt hrad_nonneg]
  have hmul := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs_sq (show 0 ≤ Real.log q / (q + 1) by positivity))
    (show 0 ≤ 2 * nK * (d : ℝ) by positivity)
  have hid :
      ((2 * (q + 1) * nK / Real.log q) * (d : ℝ) * (c + Real.log (q * (d : ℝ)) / 2) *
          (Real.log q / (q + 1))) / (2 * nK * (d : ℝ)) =
        c + Real.log q / 2 + Real.log (d : ℝ) / 2 := by
    rw [hlogqd]
    field_simp [hlogq_pos.ne', (show q + 1 ≠ 0 by linarith),
      (show nK ≠ 0 by linarith), (show (d : ℝ) ≠ 0 by linarith)]
    ring
  have hmain := natDegree_mul_absLogHeight₁_ge_single p ip K halg
  have hdiv : Real.log q / (2 * nK) ≤ Real.log q / 2 :=
    div_le_div_of_nonneg_left hlogq_pos.le zero_lt_two (by linarith)
  change s ^ 2 / (2 * nK * (d : ℝ)) * (Real.log q / (q + 1)) - Real.log q / (2 * nK) -
      Real.log (d : ℝ) / 2 ≤ (d : ℝ) * NumberField.absLogHeight₁ α at hmain
  have hdh : c ≤ (d : ℝ) * NumberField.absLogHeight₁ α := by
    rw [hid, show s ^ 2 * (Real.log q / (q + 1)) / (2 * nK * (d : ℝ)) =
      s ^ 2 / (2 * nK * (d : ℝ)) * (Real.log q / (q + 1)) by ring] at hmul
    linarith
  exact (div_le_iff₀ (by linarith)).mpr (by simpa [mul_comm] using hdh)

/-- For every `0 < c`, Lehmer's conjecture holds on `propTwoSet p ip K c`. -/
theorem lehmerConjectureOn_propTwoSet
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K]
    {c : ℝ} (hc : 0 < c) :
    NumberField.LehmerConjectureOn (propTwoSet p ip K c) := by
  rw [NumberField.lehmerConjectureOn_def]
  refine ⟨c / 2, half_pos hc, fun α hα _ halg _ ↦ ?_⟩
  have hd_pos : (0 : ℝ) < ((minpoly ℚ α).natDegree : ℝ) := by
    exact_mod_cast minpoly.natDegree_pos halg.isIntegral
  exact (div_lt_div_of_pos_right (half_lt_self hc) hd_pos).trans_le
    (absLogHeight₁_ge_of_mem_propTwoSet p ip K hc hα).2

end PropositionTwo

section CorollaryOne

section CorOneDefs

variable {Kbar : Type*} [Field Kbar] [CharZero Kbar]
variable (p : ℕ) [Fact p.Prime] (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])

/-- The set of non-torsion algebraic elements `α` satisfying the logarithmic square-root
conjugate-count condition `|S_K(α)| ≥ √(q ^ 3 * n_K * d * log d)`. -/
def corOneSet (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K] :
    Set Kbar :=
  {α : Kbar | IsAlgebraic ℚ α ∧ ¬IsOfFinOrder α ∧
    Real.sqrt ((localResidueCard p K : ℝ) ^ 3 * (localDegree p K : ℝ) *
      ((minpoly ℚ α).natDegree : ℝ) * Real.log ((minpoly ℚ α).natDegree : ℝ)) ≤
      ((inLocalFieldSet p ip K α).card : ℝ)}

/-- Unfolding lemma for `corOneSet`. -/
theorem corOneSet_def (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [FiniteDimensional ℚ_[p] K] :
    corOneSet p ip K =
      {α : Kbar | IsAlgebraic ℚ α ∧ ¬IsOfFinOrder α ∧
        Real.sqrt ((localResidueCard p K : ℝ) ^ 3 * (localDegree p K : ℝ) *
          ((minpoly ℚ α).natDegree : ℝ) * Real.log ((minpoly ℚ α).natDegree : ℝ)) ≤
          ((inLocalFieldSet p ip K α).card : ℝ)} := by
  rfl

/-- Membership characterization for `corOneSet`. -/
@[simp]
theorem mem_corOneSet_iff (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [FiniteDimensional ℚ_[p] K] (α : Kbar) :
    α ∈ corOneSet p ip K ↔
      IsAlgebraic ℚ α ∧ ¬IsOfFinOrder α ∧
      Real.sqrt ((localResidueCard p K : ℝ) ^ 3 * (localDegree p K : ℝ) *
        ((minpoly ℚ α).natDegree : ℝ) * Real.log ((minpoly ℚ α).natDegree : ℝ)) ≤
        ((inLocalFieldSet p ip K α).card : ℝ) := by
  rfl

end CorOneDefs

/-- Elementary lower bound `(x^3 * log x - x - 1) / (2 * (x + 1)) ≥ 2 / 5` for all `x ≥ 2`. -/
theorem two_fifths_le_cubic_log_sub_div {x : ℝ} (hx : 2 ≤ x) :
    2 / 5 ≤ (x ^ 3 * Real.log x - x - 1) / (2 * (x + 1)) := by
  have hlogx : (69 / 100 : ℝ) ≤ Real.log x :=
    (by linarith [Real.log_two_gt_d9] : (69 / 100 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log zero_lt_two hx)
  have ht : 0 ≤ x - 2 := sub_nonneg.mpr hx
  have hpoly : 9 * x + 9 ≤ 5 * x ^ 3 * (69 / 100 : ℝ) := by
    have hnn : 0 ≤ (69 / 20 : ℝ) * (x - 2) ^ 3 + (414 / 20 : ℝ) * (x - 2) ^ 2 +
        (648 / 20 : ℝ) * (x - 2) + (3 / 5 : ℝ) := by positivity
    linarith
  have hmul : 5 * x ^ 3 * (69 / 100 : ℝ) ≤ 5 * x ^ 3 * Real.log x :=
    mul_le_mul_of_nonneg_left hlogx (by positivity)
  rw [le_div_iff₀ (by linarith)]
  linarith

variable {Kbar : Type*} [Field Kbar] [CharZero Kbar] [IsAlgClosed Kbar]
variable (p : ℕ) [Fact p.Prime] (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])

/-- Logarithmic height lower bound on `corOneSet p ip K`:
`((q^3 * log q - q - 1) / (2 * (q + 1))) * log d - log q / (2 * n_K) ≤ d * h(α)`. -/
theorem natDegree_mul_absLogHeight₁_ge_corOneSet
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K]
    {α : Kbar} (hα : α ∈ corOneSet p ip K) :
    ((localResidueCard p K : ℝ) ^ 3 * Real.log (localResidueCard p K : ℝ) -
        (localResidueCard p K : ℝ) - 1) /
        (2 * ((localResidueCard p K : ℝ) + 1)) *
        Real.log ((minpoly ℚ α).natDegree : ℝ) -
      Real.log (localResidueCard p K : ℝ) / (2 * (localDegree p K : ℝ)) ≤
      ((minpoly ℚ α).natDegree : ℝ) * NumberField.absLogHeight₁ α := by
  obtain ⟨halg, _, hsqrt⟩ := (mem_corOneSet_iff p ip K α).mp hα
  let d : ℕ := (minpoly ℚ α).natDegree
  let q : ℝ := (localResidueCard p K : ℝ)
  let nK : ℝ := (localDegree p K : ℝ)
  let s : ℝ := ((inLocalFieldSet p ip K α).card : ℝ)
  have hd_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast minpoly.natDegree_pos halg.isIntegral
  have hq_ge : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr (two_le_localResidueCard p K)
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have hnK_pos : 0 < nK := Nat.cast_pos.mpr (localDegree_pos p K)
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd_one
  have hs_sq : q ^ 3 * nK * (d : ℝ) * Real.log (d : ℝ) ≤ s ^ 2 := by
    have h0 : 0 ≤ Real.sqrt (q ^ 3 * nK * (d : ℝ) * Real.log (d : ℝ)) := Real.sqrt_nonneg _
    nlinarith [Real.sq_sqrt (show 0 ≤ q ^ 3 * nK * (d : ℝ) * Real.log (d : ℝ) by positivity)]
  have hmul := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs_sq (show 0 ≤ Real.log q / (q + 1) by positivity))
    (show 0 ≤ 2 * nK * (d : ℝ) by positivity)
  have hid :
      (q ^ 3 * nK * (d : ℝ) * Real.log (d : ℝ) * (Real.log q / (q + 1))) /
          (2 * nK * (d : ℝ)) =
        (q ^ 3 * Real.log q) / (2 * (q + 1)) * Real.log (d : ℝ) := by
    field_simp [hnK_pos.ne', (show (d : ℝ) ≠ 0 by linarith), (show q + 1 ≠ 0 by linarith)]
  have hcomb :
      (q ^ 3 * Real.log q - q - 1) / (2 * (q + 1)) * Real.log (d : ℝ) =
        (q ^ 3 * Real.log q) / (2 * (q + 1)) * Real.log (d : ℝ) - Real.log (d : ℝ) / 2 := by
    field_simp [(show q + 1 ≠ 0 by linarith)]; ring
  have hmain := natDegree_mul_absLogHeight₁_ge_single p ip K halg
  change s ^ 2 / (2 * nK * (d : ℝ)) * (Real.log q / (q + 1)) - Real.log q / (2 * nK) -
      Real.log (d : ℝ) / 2 ≤ (d : ℝ) * NumberField.absLogHeight₁ α at hmain
  change (q ^ 3 * Real.log q - q - 1) / (2 * (q + 1)) * Real.log (d : ℝ) -
      Real.log q / (2 * nK) ≤ (d : ℝ) * NumberField.absLogHeight₁ α
  rw [hid, show s ^ 2 * (Real.log q / (q + 1)) / (2 * nK * (d : ℝ)) =
    s ^ 2 / (2 * nK * (d : ℝ)) * (Real.log q / (q + 1)) by ring] at hmul
  linarith

/-- Uniform logarithmic lower bound for `α ∈ corOneSet p ip K`:
`2 / 5 * log d - log q / (2 * n_K) ≤ d * h(α)`. -/
theorem two_fifths_log_sub_le_natDegree_mul_absLogHeight₁
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K]
    {α : Kbar} (hα : α ∈ corOneSet p ip K) :
    2 / 5 * Real.log ((minpoly ℚ α).natDegree : ℝ) -
        Real.log (localResidueCard p K : ℝ) / (2 * (localDegree p K : ℝ)) ≤
      ((minpoly ℚ α).natDegree : ℝ) * NumberField.absLogHeight₁ α := by
  obtain ⟨halg, _, _⟩ := (mem_corOneSet_iff p ip K α).mp hα
  have hlogd : 0 ≤ Real.log ((minpoly ℚ α).natDegree : ℝ) :=
    Real.log_nonneg (by exact_mod_cast minpoly.natDegree_pos halg.isIntegral)
  have hcoeff := two_fifths_le_cubic_log_sub_div
    (by exact_mod_cast two_le_localResidueCard p K : (2 : ℝ) ≤ (localResidueCard p K : ℝ))
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_right hcoeff hlogd) _).trans
    (natDegree_mul_absLogHeight₁_ge_corOneSet p ip K hα)

/-- Growth of `deg(α) * absLogHeight₁ α → ∞` as `deg(α) → ∞` on `corOneSet p ip K`. -/
theorem tendsto_natDegree_mul_absLogHeight₁_corOneSet
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K] :
    ∀ M : ℝ, ∃ D : ℕ, ∀ α ∈ corOneSet p ip K, D ≤ (minpoly ℚ α).natDegree →
      M ≤ ((minpoly ℚ α).natDegree : ℝ) * NumberField.absLogHeight₁ α := by
  intro M
  let C : ℝ := 5 / 2 * (M + Real.log (localResidueCard p K : ℝ) / (2 * (localDegree p K : ℝ)))
  obtain ⟨D, hD⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C)
  refine ⟨D, fun α hα hd ↦ ?_⟩
  have hlog : C ≤ Real.log ((minpoly ℚ α).natDegree : ℝ) := hD _ hd
  have hlower :
      M ≤ 2 / 5 * Real.log ((minpoly ℚ α).natDegree : ℝ) -
        Real.log (localResidueCard p K : ℝ) / (2 * (localDegree p K : ℝ)) := by
    dsimp only [C] at hlog; linarith
  exact hlower.trans (two_fifths_log_sub_le_natDegree_mul_absLogHeight₁ p ip K hα)

/-- Lehmer's conjecture holds on `corOneSet p ip K`. -/
theorem lehmerConjectureOn_corOneSet
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [FiniteDimensional ℚ_[p] K] :
    NumberField.LehmerConjectureOn (corOneSet p ip K) :=
  NumberField.lehmerConjectureOn_of_tendsto_mul_absLogHeight₁ fun M ↦
    let ⟨D, hD⟩ := tendsto_natDegree_mul_absLogHeight₁_corOneSet p ip K M
    ⟨D, fun α hα _ _ _ hd ↦ hD α hα hd⟩

end CorollaryOne

section NonVacuity

private def witnessF0 (d : ℕ) : ℤ[X] :=
  ∏ i ∈ Finset.range d, (Polynomial.X - Polynomial.C (i : ℤ))

private def witnessPoly (d t : ℕ) : ℤ[X] :=
  witnessF0 d + Polynomial.C ((2 : ℤ) ^ (6 * t)) *
    (Polynomial.X ^ d + Polynomial.C 3 - witnessF0 d)

private lemma witnessF0_monic (d : ℕ) : (witnessF0 d).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

private lemma witnessF0_natDegree (d : ℕ) : (witnessF0 d).natDegree = d := by
  rw [witnessF0, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
  simp_rw [Polynomial.natDegree_X_sub_C]; simp

private lemma witnessF0_coeff_zero {d : ℕ} (hd : 1 ≤ d) : (witnessF0 d).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, witnessF0, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hd) (by simp)

private lemma witnessPoly_perturb_degree_lt_F0 {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    (Polynomial.C ((2 : ℤ) ^ (6 * t)) *
      (Polynomial.X ^ d + Polynomial.C 3 - witnessF0 d)).degree < (witnessF0 d).degree := by
  rw [Polynomial.degree_eq_natDegree (witnessF0_monic d).ne_zero, witnessF0_natDegree,
    Polynomial.degree_C_mul (by positivity)]
  have hdeg_eq : (Polynomial.X ^ d : ℤ[X]).degree = (witnessF0 d).degree := by
    rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree (witnessF0_monic d).ne_zero,
      witnessF0_natDegree]
  have hlc_eq : (Polynomial.X ^ d : ℤ[X]).leadingCoeff = (witnessF0 d).leadingCoeff := by
    rw [Polynomial.leadingCoeff_X_pow, (witnessF0_monic d).leadingCoeff]
  have hsub := Polynomial.degree_sub_lt_left hdeg_eq (pow_ne_zero d Polynomial.X_ne_zero) hlc_eq
  rw [Polynomial.degree_X_pow] at hsub
  have hC : (Polynomial.C (3 : ℤ)).degree < (d : WithBot ℕ) :=
    Polynomial.degree_C_le.trans_lt (by exact_mod_cast hd)
  rw [show Polynomial.X ^ d + Polynomial.C (3 : ℤ) - witnessF0 d =
    (Polynomial.X ^ d - witnessF0 d) + Polynomial.C (3 : ℤ) by ring]
  exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hsub hC)

private lemma witnessPoly_monic {d : ℕ} (hd : 1 ≤ d) (t : ℕ) : (witnessPoly d t).Monic :=
  (witnessF0_monic d).add_of_left (witnessPoly_perturb_degree_lt_F0 hd t)

private lemma witnessPoly_natDegree {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    (witnessPoly d t).natDegree = d := by
  rw [witnessPoly, Polynomial.natDegree_add_eq_left_of_degree_lt
    (witnessPoly_perturb_degree_lt_F0 hd t), witnessF0_natDegree]

private lemma nine_dvd_one_sub_two_pow_six_mul (t : ℕ) :
    (9 : ℤ) ∣ 1 - (2 : ℤ) ^ (6 * t) := by
  have hpow : ((2 : ℤ) ^ 6 - 1) ∣ ((2 : ℤ) ^ 6) ^ t - 1 ^ t := sub_dvd_pow_sub_pow _ _ t
  rw [← pow_mul, one_pow] at hpow
  exact dvd_neg.mp
    (by simpa [neg_sub] using (show (9 : ℤ) ∣ (2 : ℤ) ^ 6 - 1 from ⟨7, by norm_num⟩).trans hpow)

private lemma witnessPoly_isEisensteinAt {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    (witnessPoly d t).IsEisensteinAt (Ideal.span {(3 : ℤ)}) := by
  have hI_ne : Ideal.span {(3 : ℤ)} ≠ ⊤ := fun h ↦ by
    have h1 := Ideal.mem_span_singleton.mp (h ▸ Submodule.mem_top : (1 : ℤ) ∈ _); omega
  refine (witnessPoly_monic hd t).isEisensteinAt_of_mem_of_notMem hI_ne ?_ ?_
  · intro n hn
    rw [witnessPoly_natDegree hd t] at hn
    rw [Ideal.mem_span_singleton, witnessPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (by omega), zero_add]
    have h3 : (3 : ℤ) ∣ 1 - (2 : ℤ) ^ (6 * t) :=
      dvd_trans ⟨3, by norm_num⟩ (nine_dvd_one_sub_two_pow_six_mul t)
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [Polynomial.coeff_C_zero, witnessF0_coeff_zero hd]
      exact ⟨(2 : ℤ) ^ (6 * t), by ring⟩
    · rw [Polynomial.coeff_C_of_ne_zero hn0,
        show (witnessF0 d).coeff n + (2 : ℤ) ^ (6 * t) * (0 - (witnessF0 d).coeff n) =
          (1 - (2 : ℤ) ^ (6 * t)) * (witnessF0 d).coeff n by ring]
      exact dvd_mul_of_dvd_left h3 _
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num
    rw [witnessPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega), zero_add,
      Polynomial.coeff_C_zero, witnessF0_coeff_zero hd,
      show (0 : ℤ) + (2 : ℤ) ^ (6 * t) * (3 - 0) = (-3) * (1 - (2 : ℤ) ^ (6 * t)) + 3 by ring]
    intro hdvd
    have h9 : (9 : ℤ) ∣ 3 :=
      (dvd_add_right (dvd_mul_of_dvd_right (nine_dvd_one_sub_two_pow_six_mul t) (-3))).mp hdvd
    omega

private lemma witnessPoly_irreducible {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    Irreducible (witnessPoly d t) :=
  (witnessPoly_isEisensteinAt hd t).irreducible
    ((Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_three)
    (witnessPoly_monic hd t).isPrimitive (by rw [witnessPoly_natDegree hd t]; omega)

private lemma witnessF0_dvd_derivative_eval {d : ℕ} (i : ℕ) (hi : i ∈ Finset.range d) :
    ∃ G : ℤ[X], witnessF0 d = (Polynomial.X - Polynomial.C (i : ℤ)) * G ∧
      (witnessF0 d).derivative.eval (i : ℤ) =
        ∏ j ∈ (Finset.range d).erase i, ((i : ℤ) - (j : ℤ)) := by
  let G : ℤ[X] := ∏ j ∈ (Finset.range d).erase i, (Polynomial.X - Polynomial.C (j : ℤ))
  have hfac : witnessF0 d = (Polynomial.X - Polynomial.C (i : ℤ)) * G :=
    (Finset.mul_prod_erase (Finset.range d) (fun j ↦ Polynomial.X - Polynomial.C (j : ℤ)) hi).symm
  refine ⟨G, hfac, ?_⟩
  rw [hfac, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
  simp [G, Polynomial.eval_prod]

private lemma padicInt_norm_ge_of_natAbs_lt64 {m : ℤ} (hm : m ≠ 0) (hm64 : m.natAbs < 64) :
    (2 : ℝ) ^ (-6 : ℤ) ≤ ‖(m : ℤ_[2])‖ := by
  have hnat : ‖(m : ℤ_[2])‖ = ‖((m.natAbs : ℕ) : ℚ_[2])‖ := by
    rw [PadicInt.norm_intCast_eq_padic_norm]
    rcases Int.natAbs_eq m with h | h
    · (conv_lhs => rw [h]); simp
    · (conv_lhs => rw [h]); simp
  rw [hnat, Padic.norm_natCast_eq_zpow (Int.natAbs_ne_zero.mpr hm)]
  have hdvd : 2 ^ padicValNat 2 m.natAbs ∣ m.natAbs := by
    rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd _ _
  have hlt : padicValNat 2 m.natAbs < 6 :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp
      ((Nat.le_of_dvd (Int.natAbs_pos.mpr hm) hdvd).trans_lt (by omega))
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

private lemma exists_witness_deg64 {Kbar : Type*} [Field Kbar] [CharZero Kbar]
    [IsAlgClosed Kbar] (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[2]) :
    ∃ α : Kbar, α ≠ 0 ∧ IsAlgebraic ℚ α ∧ ¬IsOfFinOrder α ∧
      (minpoly ℚ α).natDegree = 64 ∧
      (inLocalFieldSet 2 ip
        (⊥ : IntermediateField ℚ_[2] (AlgebraicClosure ℚ_[2])) α).card = 64 := by
  classical
  let d : ℕ := 64; let t : ℕ := 130; let P : ℤ[X] := witnessPoly d t
  have hd1 : 1 ≤ d := by norm_num [d]
  have hP_monic : P.Monic := witnessPoly_monic hd1 t
  have hP_deg : P.natDegree = d := witnessPoly_natDegree hd1 t
  have hP_rat_irr : Irreducible (P.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      hP_monic.isPrimitive).mp (witnessPoly_irreducible hd1 t)
  have hP_Kbar_deg : (P.map (Int.castRingHom Kbar)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (hP_monic.map (Int.castRingHom Kbar)).ne_zero,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _), hP_deg]
    norm_num [d]
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root (P.map (Int.castRingHom Kbar)) hP_Kbar_deg
  have hα_aeval_Q : Polynomial.aeval α (P.map (Int.castRingHom ℚ)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map,
      show (algebraMap ℚ Kbar).comp (Int.castRingHom ℚ) = Int.castRingHom Kbar from
        RingHom.ext_int _ _, ← Polynomial.eval_map]
    exact hα_root
  have hmin : minpoly ℚ α = P.map (Int.castRingHom ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hP_rat_irr hα_aeval_Q (hP_monic.map _)).symm
  have halg : IsAlgebraic ℚ α := ⟨_, (hP_monic.map _).ne_zero, hα_aeval_Q⟩
  have hdeg_α : (minpoly ℚ α).natDegree = 64 := by
    rw [hmin, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _), hP_deg]
  have hP0_dvd3 : (3 : ℤ) ∣ P.coeff 0 :=
    Ideal.mem_span_singleton.mp
      ((witnessPoly_isEisensteinAt hd1 t).mem (n := 0) (by rw [hP_deg]; omega))
  have hα0 : α ≠ 0 := by
    rintro rfl
    have hzero : (P.map (Int.castRingHom ℚ)).coeff 0 = 0 := by
      rw [← hmin, minpoly.zero, Polynomial.coeff_X_zero]
    simp only [Polynomial.coeff_map, eq_intCast, Int.cast_eq_zero] at hzero
    have hnot := (witnessPoly_isEisensteinAt hd1 t).notMem
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hnot
    exact hnot (hzero ▸ dvd_zero _)
  have hnot_fin : ¬IsOfFinOrder α := fun hfin ↦ by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hdvd_Q : minpoly ℚ α ∣ (Polynomial.X ^ n - 1 : ℚ[X]) :=
      minpoly.dvd ℚ α (by simp [hpow])
    rw [hmin] at hdvd_Q
    obtain ⟨Q, hQ⟩ := (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast P
      (Polynomial.X ^ n - 1) hP_monic.isPrimitive).mpr (by simpa using hdvd_Q)
    have hc0 := congrArg (fun f : ℤ[X] ↦ f.coeff 0) hQ
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega), zero_sub,
      AddMonoidAlgebra.coeff_one_zero, Polynomial.mul_coeff_zero] at hc0
    have h3_dvd_neg1 : (3 : ℤ) ∣ -1 := hc0 ▸ dvd_mul_of_dvd_left hP0_dvd3 _
    omega
  have h2pow : ‖((2 : ℤ) ^ (6 * t) : ℤ_[2])‖ = (2 : ℝ) ^ (-780 : ℤ) := by
    have hcast : ((2 : ℤ) ^ (6 * t) : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ (6 * t) := by push_cast; rfl
    rw [hcast, PadicInt.norm_p_pow]; rfl
  have h2pow' : ‖(((2 : ℤ) ^ (6 * t) : ℤ) : ℤ_[2])‖ = (2 : ℝ) ^ (-780 : ℤ) := by
    simpa [Int.cast_pow, Int.cast_ofNat] using h2pow
  have hhensel : ∀ i : Fin d, ∃ z : ℤ_[2],
      P.aeval z = 0 ∧ ‖z - (i.1 : ℤ_[2])‖ < ‖P.derivative.aeval (i.1 : ℤ_[2])‖ ∧
        ‖P.derivative.aeval (i.1 : ℤ_[2])‖ =
          ‖((Polynomial.eval (i.1 : ℤ) (witnessF0 d).derivative : ℤ) : ℤ_[2])‖ := by
    intro i
    obtain ⟨G, hfac, hderiv_eq⟩ := witnessF0_dvd_derivative_eval i.1 (Finset.mem_range.mpr i.isLt)
    let Di : ℤ := Polynomial.eval (i.1 : ℤ) (witnessF0 d).derivative
    have hDi_norm : (2 : ℝ) ^ (-384 : ℤ) ≤ ‖(Di : ℤ_[2])‖ := by
      have hprod : ‖(Di : ℤ_[2])‖ =
          ∏ j ∈ (Finset.range d).erase i.1, ‖((i.1 : ℤ_[2]) - (j : ℤ_[2]))‖ := by
        dsimp only [Di]; rw [hderiv_eq, Int.cast_prod, norm_prod]; simp
      have hfac_ge : ∀ j ∈ (Finset.range d).erase i.1,
          (2 : ℝ) ^ (-6 : ℤ) ≤ ‖((i.1 : ℤ_[2]) - (j : ℤ_[2]))‖ := fun j hj ↦ by
        have hij : i.1 ≠ j := (Finset.mem_erase.mp hj).1.symm
        have hj_lt : j < 64 := Finset.mem_range.mp (Finset.erase_subset _ _ hj)
        have hi_lt : i.1 < 64 := i.isLt
        simpa using
          padicInt_norm_ge_of_natAbs_lt64 (m := (i.1 : ℤ) - (j : ℤ)) (by omega) (by omega)
      have hcard_le : ((Finset.range d).erase i.1).card ≤ 64 :=
        Finset.card_erase_le.trans (by simp [d])
      refine (show (2 : ℝ) ^ (-384 : ℤ) ≤
          ((2 : ℝ) ^ (-6 : ℤ)) ^ ((Finset.range d).erase i.1).card by
        rw [← zpow_natCast, ← zpow_mul]
        exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)).trans ?_
      rw [hprod, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfac_ge
    have hF0_zero : Polynomial.aeval (i.1 : ℤ_[2]) (witnessF0 d) = 0 := by
      simpa using congrArg (Polynomial.aeval (i.1 : ℤ_[2])) hfac
    have hP_eval : ‖P.aeval (i.1 : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-780 : ℤ) := by
      rw [show P.aeval (i.1 : ℤ_[2]) =
          ((2 : ℤ) ^ (6 * t) : ℤ_[2]) * ((i.1 : ℤ_[2]) ^ d + 3) by
        simp only [P, witnessPoly, map_add, map_mul, map_pow, map_sub, Polynomial.aeval_X,
          map_ofNat, hF0_zero, zero_add, sub_zero]; simp, norm_mul, h2pow]
      exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
    have hpert :
        ‖(Polynomial.C ((2 : ℤ) ^ (6 * t)) *
          (Polynomial.X ^ d + Polynomial.C 3 - witnessF0 d)).derivative.aeval (i.1 : ℤ_[2])‖ ≤
          (2 : ℝ) ^ (-780 : ℤ) := by
      rw [Polynomial.derivative_C_mul, map_mul, Polynomial.aeval_C, eq_intCast, norm_mul, h2pow']
      exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
    have hderiv_norm : ‖P.derivative.aeval (i.1 : ℤ_[2])‖ = ‖(Di : ℤ_[2])‖ := by
      have hF0_deriv : (witnessF0 d).derivative.aeval (i.1 : ℤ_[2]) = (Di : ℤ_[2]) := by
        rw [Polynomial.aeval_def, algebraMap_int_eq]; simp [Di]
      rw [show P.derivative.aeval (i.1 : ℤ_[2]) = (Di : ℤ_[2]) +
        (Polynomial.C ((2 : ℤ) ^ (6 * t)) *
          (Polynomial.X ^ d + Polynomial.C 3 - witnessF0 d)).derivative.aeval (i.1 : ℤ_[2]) by
        dsimp only [P]; rw [witnessPoly, Polynomial.derivative_add, map_add, hF0_deriv]]
      have hlt := hpert.trans_lt
        ((zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num)).trans_le hDi_norm)
      rw [PadicInt.norm_add_eq_max_of_ne hlt.ne', max_eq_left hlt.le]
    have hhensel_cond : ‖P.aeval (i.1 : ℤ_[2])‖ < ‖P.derivative.aeval (i.1 : ℤ_[2])‖ ^ 2 := by
      have hsq : (2 : ℝ) ^ (-768 : ℤ) ≤ ‖P.derivative.aeval (i.1 : ℤ_[2])‖ ^ 2 := by
        rw [hderiv_norm, show (2 : ℝ) ^ (-768 : ℤ) = ((2 : ℝ) ^ (-384 : ℤ)) ^ 2 by
          rw [← zpow_natCast, ← zpow_mul]; norm_num]
        exact pow_le_pow_left₀ (by positivity) hDi_norm 2
      exact hP_eval.trans_lt
        ((zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num)).trans_le hsq)
    obtain ⟨z, hz_root, hz_dist, _, _⟩ := hensels_lemma hhensel_cond
    exact ⟨z, hz_root, hz_dist, hderiv_norm⟩
  choose z hz_mem using hhensel
  have hz_inj : Function.Injective z := fun i j hij_eq ↦ by
    by_contra hij
    have hij_nat : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    have hi : i.1 ∈ Finset.range d := Finset.mem_range.mpr i.isLt
    have hj : j.1 ∈ Finset.range d := Finset.mem_range.mpr j.isLt
    obtain ⟨mi, hmi⟩ : ((i.1 : ℤ) - (j.1 : ℤ)) ∣
        Polynomial.eval (i.1 : ℤ) (witnessF0 d).derivative := by
      rw [(witnessF0_dvd_derivative_eval i.1 hi).choose_spec.2]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hij_nat.symm, hj⟩)
    obtain ⟨mj, hmj⟩ : ((j.1 : ℤ) - (i.1 : ℤ)) ∣
        Polynomial.eval (j.1 : ℤ) (witnessF0 d).derivative := by
      rw [(witnessF0_dvd_derivative_eval j.1 hj).choose_spec.2]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hij_nat, hi⟩)
    have hnorm_i : ‖z i - (i.1 : ℤ_[2])‖ < ‖(i.1 : ℤ_[2]) - (j.1 : ℤ_[2])‖ := by
      refine (hz_mem i).2.1.trans_le ((hz_mem i).2.2.symm ▸ ?_)
      rw [hmi, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
    have hnorm_j : ‖z j - (j.1 : ℤ_[2])‖ < ‖(i.1 : ℤ_[2]) - (j.1 : ℤ_[2])‖ := by
      refine (hz_mem j).2.1.trans_le ((hz_mem j).2.2.symm ▸ ?_)
      rw [hmj, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, norm_mul,
        norm_sub_rev]
      exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
    have hcontra : ‖(i.1 : ℤ_[2]) - (j.1 : ℤ_[2])‖ < ‖(i.1 : ℤ_[2]) - (j.1 : ℤ_[2])‖ :=
      calc ‖(i.1 : ℤ_[2]) - (j.1 : ℤ_[2])‖
          = ‖((i.1 : ℤ_[2]) - z i) + (z j - (j.1 : ℤ_[2]))‖ := by rw [hij_eq]; ring_nf
        _ ≤ max ‖(i.1 : ℤ_[2]) - z i‖ ‖z j - (j.1 : ℤ_[2])‖ := PadicInt.nonarchimedean _ _
        _ < ‖(i.1 : ℤ_[2]) - (j.1 : ℤ_[2])‖ :=
            max_lt (norm_sub_rev (z i) (i.1 : ℤ_[2]) ▸ hnorm_i) hnorm_j
    exact lt_irrefl _ hcontra
  let R := AlgebraicClosure ℚ_[2]
  let w : Fin d → R := fun i ↦ algebraMap ℚ_[2] R (z i : ℚ_[2])
  have hw_inj : Function.Injective w := fun i j h ↦
    hz_inj (PadicInt.coe_inj.mp ((algebraMap ℚ_[2] R).injective h))
  have hw_root : ∀ i : Fin d, w i ∈ (minpoly ℚ α).aroots R := fun i ↦ by
    rw [Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero halg.isIntegral, ?_⟩
    rw [hmin, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
    let φ : ℤ_[2] →+* R := (algebraMap ℚ_[2] R).comp (algebraMap ℤ_[2] ℚ_[2])
    have hsub : Polynomial.aeval (w i) P = φ (Polynomial.aeval (z i) P) := by
      rw [show w i = φ (z i) from rfl, Polynomial.aeval_def, Polynomial.aeval_def,
        show algebraMap ℤ R = φ.comp (algebraMap ℤ ℤ_[2]) from RingHom.ext_int _ _]
      exact (Polynomial.hom_eval₂ P (algebraMap ℤ ℤ_[2]) φ (z i)).symm
    rw [hsub, (hz_mem i).1, map_zero]
  have himg_eq : (conjugateSet α).image ip = ((minpoly ℚ α).aroots R).toFinset := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
      refine ⟨minpoly.ne_zero halg.isIntegral, ?_⟩
      have h0 := congrArg ip (aeval_minpoly_of_mem_conjugateSet hβ)
      rwa [map_zero, ← Polynomial.aeval_algHom_apply] at h0
    · rw [Finset.card_image_of_injOn (f := ⇑ip) (fun _ _ _ _ h ↦ ip.injective h),
        card_conjugateSet_eq_natDegree α]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots_map_le_natDegree _)
  have hcard_ge : 64 ≤ (inLocalFieldSet 2 ip
      (⊥ : IntermediateField ℚ_[2] (AlgebraicClosure ℚ_[2])) α).card := by
    let S := Finset.univ.image w
    have hS_sub : S ⊆ (conjugateSet α).image ip := fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rw [himg_eq, Multiset.mem_toFinset]; exact hw_root i
    have hS_bot : ∀ x ∈ S, x ∈ (⊥ : IntermediateField ℚ_[2] (AlgebraicClosure ℚ_[2])) :=
      fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact IntermediateField.algebraMap_mem ⊥ (z i : ℚ_[2])
    have hcard_le_in : S.card ≤ ((inLocalFieldSet 2 ip
        (⊥ : IntermediateField ℚ_[2] (AlgebraicClosure ℚ_[2])) α).image ip).card := by
      refine Finset.card_le_card fun x hx ↦ ?_
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp (hS_sub hx)
      exact Finset.mem_image_of_mem ip
        ((mem_inLocalFieldSet_iff 2 ip ⊥ α β).mpr ⟨hβ, hS_bot _ hx⟩)
    rw [Finset.card_image_of_injOn (f := ⇑ip) (fun _ _ _ _ h ↦ ip.injective h),
      Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin] at hcard_le_in
    exact hcard_le_in
  have hcard_le := (card_inLocalFieldSet_le 2 ip
    (⊥ : IntermediateField ℚ_[2] (AlgebraicClosure ℚ_[2])) α).trans_eq hdeg_α
  exact ⟨α, hα0, halg, hnot_fin, hdeg_α, le_antisymm hcard_le hcard_ge⟩

private lemma localDegree_bot (p : ℕ) [Fact p.Prime] :
    localDegree p (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) = 1 := by
  rw [localDegree_def]; exact IntermediateField.finrank_bot

private lemma localResidueCard_bot (p : ℕ) [Fact p.Prime] :
    localResidueCard p (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) = p := by
  have hmul :
      localRamificationIndex p (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) *
        localInertiaDegree p (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) = 1 := by
    rw [localRamificationIndex_mul_localInertiaDegree, localDegree_bot]
  have hf : localInertiaDegree p (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) = 1 := by
    nlinarith [localRamificationIndex_pos p
      (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))]
  rw [localResidueCard_def, hf, pow_one]

/-- Non-vacuity witness for `corOneSet` at `p = 2`, `K = ℚ_[2]`:
there exists a nonzero `α ∈ corOneSet 2 ip ⊥` (of degree `64`). -/
theorem exists_mem_corOneSet_ne_zero {Kbar : Type*} [Field Kbar] [CharZero Kbar]
    [IsAlgClosed Kbar] (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[2]) :
    ∃ α ∈ corOneSet (p := 2) ip (⊥ : IntermediateField ℚ_[2] (AlgebraicClosure ℚ_[2])),
      α ≠ 0 := by
  obtain ⟨α, hα0, halg, hnot_fin, hdeg, hcard⟩ := exists_witness_deg64 ip
  refine ⟨α, (mem_corOneSet_iff 2 ip ⊥ α).mpr ⟨halg, hnot_fin, ?_⟩, hα0⟩
  rw [localResidueCard_bot, localDegree_bot, hdeg, hcard]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hlog64 : Real.log ((64 : ℕ) : ℝ) = 6 * Real.log 2 := by
    rw [show ((64 : ℕ) : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog2 : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  rw [hlog64]; norm_num; linarith

/-- Non-vacuity witness for `propTwoSet` at `p = 2`, `K = ℚ_[2]`, `c = 1 / 10`:
there exists a nonzero `α ∈ propTwoSet 2 ip ⊥ (1 / 10)` (of degree `64`). -/
theorem exists_mem_propTwoSet_ne_zero {Kbar : Type*} [Field Kbar] [CharZero Kbar]
    [IsAlgClosed Kbar] (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[2]) :
    ∃ α ∈ propTwoSet (p := 2) ip (⊥ : IntermediateField ℚ_[2] (AlgebraicClosure ℚ_[2])) (1 / 10),
      α ≠ 0 := by
  obtain ⟨α, hα0, halg, hnot_fin, hdeg, hcard⟩ := exists_witness_deg64 ip
  refine ⟨α, (mem_propTwoSet_iff 2 ip ⊥ (1 / 10) α).mpr ⟨halg, hnot_fin, ?_⟩, hα0⟩
  rw [localResidueCard_bot, localDegree_bot, hdeg, hcard]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hlog128 : Real.log (((2 : ℕ) : ℝ) * ((64 : ℕ) : ℝ)) = 7 * Real.log 2 := by
    rw [show (((2 : ℕ) : ℝ) * ((64 : ℕ) : ℝ)) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsimpl :
      2 * (((2 : ℕ) : ℝ) + 1) * ((1 : ℕ) : ℝ) / Real.log (((2 : ℕ) : ℝ)) * ((64 : ℕ) : ℝ) *
          (1 / 10 + 7 * Real.log 2 / 2) = (384 / 10) / Real.log 2 + 1344 := by
    norm_num; field_simp [hlog2_pos.ne']; ring
  have hdiv : (384 / 10 : ℝ) / Real.log 2 ≤ (384 / 10 : ℝ) / (69 / 100 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog2_gt.le
  rw [hlog128, hsimpl]; norm_num at hdiv ⊢; linarith

/-- Nonemptiness of `propTwoSet` for `p = 2`, `K = ℚ_[2]`, and `c = 1 / 10`. -/
theorem nonempty_propTwoSet_small_c {Kbar : Type*} [Field Kbar] [CharZero Kbar]
    [IsAlgClosed Kbar] (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[2]) :
    (propTwoSet (p := 2) ip
      (⊥ : IntermediateField ℚ_[2] (AlgebraicClosure ℚ_[2])) (1 / 10)).Nonempty :=
  let ⟨α, hα, _⟩ := exists_mem_propTwoSet_ne_zero ip
  ⟨α, hα⟩

end NonVacuity

end Papers.arxiv_2507_20141
