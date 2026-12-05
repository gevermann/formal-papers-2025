module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliran Sherzer, Yehezkel Resheff, Miklos
   Telek, "An Unconstrained Optimization Approach to Moment Fitting with Phase Type
   Distributions", arXiv:2505.20379, https://arxiv.org/abs/2505.20379. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2505_20379.Coxian

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Sum
import Papers.arxiv_2505_20379.GeneralReparam
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Hyper-Erlang Phase-Type Representations, Unconstrained Re-parametrization, and CF3 Inclusion

This module formalizes the Markovian Hyper-Erlang phase-type family, closed-form combinatorial
Erlang and Hyper-Erlang raw moment identities, the unconstrained softmax/square re-parametrization
$\psi$, the exact interior image theorem, boundary and single-block counterexamples, closure
density and unconstrained moment-fitting loss equivalence, the algebraic Cumani CF3 inclusion of
Hyper-Erlang distributions into extended $[0, 1]$-Coxian distributions, the strict $p < 1$ Coxian
separation counterexample, and the experimental block-size configurations in Lean with standard
axioms.

## Main declarations

- **Erlang and Hyper-Erlang representations**: `IsHyperErlangParams`,
  `IsInteriorHyperErlangParams`, `IsStrictHyperErlangParams`, `erlangSubgenerator`,
  `det_erlangSubgenerator`, `neg_erlangSubgenerator_inv`, `phMatrixMoment_erlang`,
  `hyperErlangEquiv`, `val_hyperErlangEquiv_apply`, `hyperErlangAlpha`, `hyperErlangSubgenerator`,
  `hyperErlangSubgeneratorSq`, `setOf_hyperErlangSubgenerator_eq_sq`,
  `det_hyperErlangSubgenerator`, `IsHyperErlangParams.isMarkovianPH`,
  `phSurvival_hyperErlang_of_nonneg`, `IsHyperErlangParams.phCDF_hyperErlang`,
  `phDensity_hyperErlang`, `hyperErlangMoment`, `phMatrixMoment_hyperErlang`.
- **Re-parametrization $\psi$, counterexamples, and loss equivalence**: `hyperErlangParamDomain`,
  `isOpen_hyperErlangParamDomain`, `psiOmega`, `psiLambda`, `psiMap`, `contDiff_psiMap`,
  `psiRightInv`, `image_psiMap_hyperErlangParamDomain`, `isHyperErlangParams_of_mem_image_psiMap`,
  `hyperErlangZeroOmegaCounterexample_notMem_image_psiMap`,
  `setOf_isStrictHyperErlangParams_fin_one_eq_empty`,
  `image_psiMap_hyperErlangParamDomain_fin_one`, `IsHyperErlangParams.mem_closure_image_psiMap`,
  `unconstrainedHyperErlangMomentLoss`, `contDiffOn_unconstrainedHyperErlangMomentLoss`,
  `differentiableOn_unconstrainedHyperErlangMomentLoss`,
  `sInf_unconstrainedHyperErlangMomentLoss_eq`.
- **Cumani CF3 inclusion, strict $p < 1$ separation, and block configurations**:
  `exists_antitone_serial_survival_of_erlang`, `IsHyperErlangParams.exists_extendedCoxianParams`,
  `generalPHLaws`, `extendedCoxianPHLaws`, `validCoxianPHLaws`, `hyperErlangPHLaws`,
  `hyperErlangPHLaws_subset_extendedCoxianPHLaws`, `extendedCoxianPHLaws_subset_generalPHLaws`,
  `hyperErlangPHLaws_ssubset_extendedCoxianPHLaws_fin_two`,
  `IsMarkovianPH.phDensity_eq_of_phMeasure_eq`, `phMeasure_coxian_ne_hyperErlang_of_two_le`,
  `phMeasure_coxian_ne_hyperErlangStrictCoxianSep`,
  `not_hyperErlangPHLaws_subset_validCoxianPHLaws_fin_four`, `hyperErlangBlocks20`,
  `hyperErlangBlocks50`, `hyperErlangBlocks100`.

## Source correspondence

- `arxiv.tex` (`arXiv:2505.20379v1`): Section 4.3 (lines 540–669,
  Figure 2, `\label{eq:parametrization-Erlang}`, `\label{eq:momerlang}`,
  `\label{eq:parametrization-matrix-Erlang}`, `\label{eq:re-parametrization-Erlang}`,
  `\label{eq:parametrization-map-Erlang}`, Proposition 3, `\label{eq:opt-unconstrained-Erlang}`),
  Section 6.1.1 (`\label{sec:sampling}`, line 752), and Section 6.1.2 (`\label{subsec:testset}`,
  line 763).
- `appendix_process_settings.tex` (Appendix B, lines 4–6).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2505_20379

/-! ### 1. Hyper-Erlang Parameter Predicates and Single Erlang Blocks -/

section ErlangBlock

/-- Valid Hyper-Erlang parameter pair `(ω, lam)`: `IsProbVec ω` and `∀ j, 0 < lam j`. -/
def IsHyperErlangParams {k : ℕ} (ω lam : Fin k → ℝ) : Prop := IsProbVec ω ∧ ∀ j, 0 < lam j

theorem isHyperErlangParams_def {k : ℕ} (ω lam : Fin k → ℝ) :
    IsHyperErlangParams ω lam ↔ IsProbVec ω ∧ ∀ j, 0 < lam j := Iff.rfl
@[simp, grind =] theorem isHyperErlangParams_iff {k : ℕ} {ω lam : Fin k → ℝ} :
    IsHyperErlangParams ω lam ↔ IsProbVec ω ∧ ∀ j, 0 < lam j := Iff.rfl
theorem IsHyperErlangParams.isProbVec {k : ℕ} {ω lam : Fin k → ℝ}
    (h : IsHyperErlangParams ω lam) : IsProbVec ω := h.1
theorem IsHyperErlangParams.lam_pos {k : ℕ} {ω lam : Fin k → ℝ}
    (h : IsHyperErlangParams ω lam) (j : Fin k) : 0 < lam j := h.2 j
theorem IsHyperErlangParams.pos_k {k : ℕ} {ω lam : Fin k → ℝ}
    (h : IsHyperErlangParams ω lam) : 0 < k := h.1.pos_n

/-- Strictly interior Hyper-Erlang parameter pair: `0 < ω j`, `∑ j, ω j = 1`, `0 < lam j`. -/
def IsInteriorHyperErlangParams {k : ℕ} (ω lam : Fin k → ℝ) : Prop :=
  (∀ j, 0 < ω j) ∧ ∑ j, ω j = 1 ∧ ∀ j, 0 < lam j

theorem isInteriorHyperErlangParams_def {k : ℕ} (ω lam : Fin k → ℝ) :
    IsInteriorHyperErlangParams ω lam ↔ (∀ j, 0 < ω j) ∧ ∑ j, ω j = 1 ∧ ∀ j, 0 < lam j := Iff.rfl
@[simp, grind =] theorem isInteriorHyperErlangParams_iff {k : ℕ} {ω lam : Fin k → ℝ} :
    IsInteriorHyperErlangParams ω lam ↔ (∀ j, 0 < ω j) ∧ ∑ j, ω j = 1 ∧ ∀ j, 0 < lam j := Iff.rfl
theorem IsInteriorHyperErlangParams.isHyperErlangParams {k : ℕ} {ω lam : Fin k → ℝ}
    (h : IsInteriorHyperErlangParams ω lam) : IsHyperErlangParams ω lam :=
  ⟨isProbVec_iff.mpr ⟨fun j ↦ (h.1 j).le, h.2.1⟩, h.2.2⟩

/-- Hyper-Erlang parameter inequalities with strict upper mixture-weight bound
$0 \le \omega_j < 1$, $\sum_j \omega_j = 1$, $\lambda_j > 0$. -/
def IsStrictHyperErlangParams {k : ℕ} (ω lam : Fin k → ℝ) : Prop :=
  (∀ j, 0 ≤ ω j ∧ ω j < 1) ∧ ∑ j, ω j = 1 ∧ ∀ j, 0 < lam j

theorem isStrictHyperErlangParams_def {k : ℕ} (ω lam : Fin k → ℝ) :
    IsStrictHyperErlangParams ω lam ↔
      (∀ j, 0 ≤ ω j ∧ ω j < 1) ∧ ∑ j, ω j = 1 ∧ ∀ j, 0 < lam j := Iff.rfl
@[simp, grind =] theorem isStrictHyperErlangParams_iff {k : ℕ} {ω lam : Fin k → ℝ} :
    IsStrictHyperErlangParams ω lam ↔
      (∀ j, 0 ≤ ω j ∧ ω j < 1) ∧ ∑ j, ω j = 1 ∧ ∀ j, 0 < lam j := Iff.rfl
theorem IsStrictHyperErlangParams.isHyperErlangParams {k : ℕ} {ω lam : Fin k → ℝ}
    (h : IsStrictHyperErlangParams ω lam) : IsHyperErlangParams ω lam :=
  ⟨isProbVec_iff.mpr ⟨fun j ↦ (h.1 j).1, h.2.1⟩, h.2.2⟩

/-- **Erlang subgenerator matrix** of phase order `d` and rate `rate`. -/
def erlangSubgenerator (d : ℕ) (rate : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  serialSubgenerator (fun _ : Fin d ↦ rate)

theorem erlangSubgenerator_def (d : ℕ) (rate : ℝ) :
    erlangSubgenerator d rate = serialSubgenerator (fun _ : Fin d ↦ rate) := rfl
@[simp, grind =] theorem erlangSubgenerator_diag (d : ℕ) (rate : ℝ) (a : Fin d) :
    erlangSubgenerator d rate a a = -rate := by rw [erlangSubgenerator_def, serialSubgenerator_diag]
theorem erlangSubgenerator_of_val_eq_succ (d : ℕ) (rate : ℝ) {a b : Fin d} (h : b.val = a.val + 1) :
    erlangSubgenerator d rate a b = rate := by
  rw [erlangSubgenerator_def, serialSubgenerator_def, coxianSubgenerator_of_val_eq_succ _ _ h,
    one_mul]
@[simp, grind =] theorem erlangSubgenerator_succ (d : ℕ) (rate : ℝ) (a : Fin d)
    (ha : a.val + 1 < d) : erlangSubgenerator d rate a ⟨a.val + 1, ha⟩ = rate :=
  erlangSubgenerator_of_val_eq_succ d rate rfl
theorem erlangSubgenerator_of_ne (d : ℕ) (rate : ℝ) {a b : Fin d}
    (hab : a ≠ b) (hsucc : b.val ≠ a.val + 1) : erlangSubgenerator d rate a b = 0 :=
  serialSubgenerator_of_ne (fun _ : Fin d ↦ rate) hab hsucc
theorem isUpperTriangular_erlangSubgenerator (d : ℕ) (rate : ℝ) :
    (erlangSubgenerator d rate).BlockTriangular id := by
  rw [erlangSubgenerator_def, serialSubgenerator_def]
  exact isUpperTriangular_coxianSubgenerator _ _

/-- Exact determinant of an Erlang block: `(erlangSubgenerator d rate).det = (-rate) ^ d`. -/
@[simp] theorem det_erlangSubgenerator (d : ℕ) (rate : ℝ) :
    (erlangSubgenerator d rate).det = (-rate) ^ d := by
  rw [erlangSubgenerator_def, serialSubgenerator_def, det_coxianSubgenerator, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Whenever `0 < rate`, `erlangSubgenerator d rate` is a valid subgenerator. -/
theorem isSubgenerator_erlangSubgenerator {d : ℕ} {rate : ℝ} (hrate : 0 < rate) :
    IsSubgenerator (erlangSubgenerator d rate) := isSubgenerator_serialSubgenerator fun _ ↦ hrate

/-- For `0 < d` and `0 < rate`, `(coxianAlpha d, erlangSubgenerator d rate)` is a Markovian PH. -/
theorem isMarkovianPH_erlang {d : ℕ} {rate : ℝ} (hd : 0 < d) (hrate : 0 < rate) :
    IsMarkovianPH (coxianAlpha d) (erlangSubgenerator d rate) :=
  isMarkovianPH_iff.mpr ⟨isProbVec_coxianAlpha hd, isSubgenerator_erlangSubgenerator hrate⟩

/-- For `2 ≤ d`, the Erlang density `phDensity (coxianAlpha d) (erlangSubgenerator d rate)` tends to
`0` as `x → 0⁺`. -/
theorem tendsto_phDensity_erlang_nhdsWithin_zero_of_two_le {d : ℕ} (hd : 2 ≤ d) (rate : ℝ) :
    Tendsto (phDensity (coxianAlpha d) (erlangSubgenerator d rate))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  rw [erlangSubgenerator_def, serialSubgenerator_def]
  simpa using tendsto_phDensity_coxian_nhdsWithin_zero_of_two_le hd (fun _ : Fin d ↦ rate)
    (fun _ : Fin (d - 1) ↦ (1 : ℝ))

private lemma sum_serialSubgenerator_mul {n : ℕ} (μ : Fin n → ℝ) (r : Fin n) (g : Fin n → ℝ) :
    ∑ q : Fin n, serialSubgenerator μ r q * g q =
      (-μ r) * g r + if hr : r.val + 1 < n then μ r * g ⟨r.val + 1, hr⟩ else 0 := by
  by_cases hr : r.val + 1 < n
  · let r1 : Fin n := ⟨r.val + 1, hr⟩
    have hr1_ne : r1 ≠ r := fun h ↦ by have hv := congrArg Fin.val h; dsimp [r1] at hv; omega
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.add_sum_erase (Finset.univ.erase r) _
        (Finset.mem_erase.mpr ⟨hr1_ne, Finset.mem_univ r1⟩)]
    have h0 : ∑ q ∈ (Finset.univ.erase r).erase r1, serialSubgenerator μ r q * g q = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by
        rw [serialSubgenerator_of_ne μ (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1.symm
          (fun hv ↦ (Finset.mem_erase.mp hq).1 (Fin.ext hv)), zero_mul]
    simp [hr, r1, h0]
  · rw [Finset.sum_eq_single r (fun q _ hqr ↦ by
      rw [serialSubgenerator_of_ne μ hqr.symm (by omega), zero_mul])
      (fun hm ↦ absurd (Finset.mem_univ r) hm)]; simp [hr]

/-- Exact upper-triangular inverse of `-erlangSubgenerator d rate` for `rate ≠ 0`. -/
theorem neg_erlangSubgenerator_inv (d : ℕ) {rate : ℝ} (hrate : rate ≠ 0) :
    (-erlangSubgenerator d rate)⁻¹ = Matrix.of fun a b : Fin d ↦ if a ≤ b then rate⁻¹ else 0 := by
  refine Matrix.inv_eq_right_inv ?_; ext a c
  have hrow : ((-erlangSubgenerator d rate) *
      Matrix.of (fun p q : Fin d ↦ if p ≤ q then rate⁻¹ else 0)) a c =
      -(∑ b : Fin d, serialSubgenerator (fun _ : Fin d ↦ rate) a b *
        (if b ≤ c then rate⁻¹ else 0)) := by
    rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [Matrix.neg_apply, Matrix.of_apply, erlangSubgenerator_def, neg_mul]
  rw [hrow, sum_serialSubgenerator_mul]
  by_cases ha : a.val + 1 < d
  · simp only [ha, ↓reduceDIte]
    by_cases hac : a = c
    · subst hac; simp [show ¬(⟨a.val + 1, ha⟩ : Fin d) ≤ a by simp [Fin.le_def],
        mul_inv_cancel₀ hrate]
    · by_cases hlt : a < c
      · simp [hac, hlt.le, show (⟨a.val + 1, ha⟩ : Fin d) ≤ c from
          Fin.le_def.mpr (by dsimp; have := Fin.lt_def.mp hlt; omega)]
      · have hgt : c < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hac)
        simp [hac, not_le.mpr hgt, show ¬((⟨a.val + 1, ha⟩ : Fin d) ≤ c) from
          not_le.mpr (Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp hgt; omega))]
  · simp only [ha, ↓reduceDIte, add_zero]
    by_cases hac : a = c
    · subst hac; simp [mul_inv_cancel₀ hrate]
    · have hgt : c < a := Fin.lt_def.mpr (by
        have hne : c.val ≠ a.val := fun hv ↦ hac (Fin.ext hv).symm; omega)
      simp [hac, not_le.mpr hgt]

private lemma sum_filter_le_choose {d : ℕ} (a : Fin d) (i : ℕ) :
    ∑ b : Fin d, (if a ≤ b then ((d - 1 - b.val + i).choose i : ℝ) else 0) =
      ((d - 1 - a.val + (i + 1)).choose (i + 1) : ℝ) := by
  rw [← Finset.sum_filter]
  have hbij : ∑ b ∈ Finset.univ.filter (fun b : Fin d ↦ a ≤ b),
      ((d - 1 - b.val + i).choose i : ℝ) =
      ∑ r ∈ Finset.range (d - 1 - a.val + 1), ((r + i).choose i : ℝ) :=
    Finset.sum_bij (fun (b : Fin d) _ ↦ d - 1 - b.val)
      (fun b hb ↦ Finset.mem_range.mpr
        (by have := Fin.le_def.mp (Finset.mem_filter.mp hb).2; omega))
      (fun _ _ _ _ _ ↦ Fin.ext (by omega))
      (fun r hr ↦ by
        have := Finset.mem_range.mp hr
        exact ⟨⟨d - 1 - r, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.le_def.mpr (by dsimp; omega)⟩, by dsimp; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, ← Nat.cast_sum, Nat.sum_range_add_choose, Nat.add_assoc]

private lemma neg_erlangSubgenerator_inv_pow_mulVec_ones {d : ℕ} {rate : ℝ} (hrate : rate ≠ 0) :
    ∀ (i : ℕ) (a : Fin d), (((-erlangSubgenerator d rate)⁻¹ ^ i) *ᵥ onesVec d) a =
      ((d - 1 - a.val + i).choose i : ℝ) * rate⁻¹ ^ i
  | 0, _ => by simp
  | i + 1, a => by
      rw [pow_succ', ← Matrix.mulVec_mulVec,
        funext (neg_erlangSubgenerator_inv_pow_mulVec_ones hrate i),
        neg_erlangSubgenerator_inv d hrate, Matrix.mulVec, dotProduct]
      calc ∑ b : Fin d, Matrix.of (fun p q : Fin d ↦ if p ≤ q then rate⁻¹ else 0) a b *
            (((d - 1 - b.val + i).choose i : ℝ) * rate⁻¹ ^ i)
          = ∑ b : Fin d,
              (if a ≤ b then ((d - 1 - b.val + i).choose i : ℝ) else 0) * rate⁻¹ ^ (i + 1) :=
            Finset.sum_congr rfl fun b _ ↦ by
              rw [Matrix.of_apply]; split_ifs
              · simp [pow_succ]; ring
              · simp
        _ = ((d - 1 - a.val + (i + 1)).choose (i + 1) : ℝ) * rate⁻¹ ^ (i + 1) := by
            rw [← Finset.sum_mul, sum_filter_le_choose a i]

/-- **Exact Combinatorial Erlang Raw Moment Formula**: for `0 < d`, `0 < rate`, and `i : ℕ`,
`phMatrixMoment (coxianAlpha d) (erlangSubgenerator d rate) i =
i! * choose(d + i - 1, i) * rate⁻¹ ^ i`. -/
theorem phMatrixMoment_erlang {d : ℕ} {rate : ℝ} (hd : 0 < d) (hrate : 0 < rate) (i : ℕ) :
    phMatrixMoment (coxianAlpha d) (erlangSubgenerator d rate) i =
      (i.factorial : ℝ) * ((d + i - 1).choose i : ℝ) * rate⁻¹ ^ i := by
  rw [phMatrixMoment_eq_neg_inv_pow, ← Matrix.dotProduct_mulVec, dotProduct,
    Finset.sum_eq_single ⟨0, hd⟩]
  · simp only [coxianAlpha_apply, ↓reduceIte, one_mul,
      neg_erlangSubgenerator_inv_pow_mulVec_ones hrate.ne' i ⟨0, hd⟩]
    rw [show d - 1 - (0 : ℕ) + i = d + i - 1 by omega, mul_assoc]
  · intro a _ ha; simp [show a.val ≠ 0 from fun h ↦ ha (Fin.ext h)]
  · intro hm; exact absurd (Finset.mem_univ _) hm

end ErlangBlock

/-! ### 2. Hyper-Erlang Block-Sum Markovian Representation and Mixture Laws -/

section HyperErlangRepresentation

/-- Canonical order-preserving block-index equivalence `(Σ j : Fin k, Fin (d j)) ≃ Fin n`. -/
def hyperErlangEquiv {k n : ℕ} (d : Fin k → ℕ) (hn : ∑ j, d j = n) :
    (Σ j : Fin k, Fin (d j)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hn)
theorem hyperErlangEquiv_def {k n : ℕ} (d : Fin k → ℕ) (hn : ∑ j, d j = n) :
    hyperErlangEquiv d hn = finSigmaFinEquiv.trans (finCongr hn) := rfl

/-- Explicit block-offset index formula: `(hyperErlangEquiv d hn ⟨j, a⟩).val` equals
`(∑ r ∈ Finset.Iio j, d r) + a.val`. -/
theorem val_hyperErlangEquiv_apply {k n : ℕ} (d : Fin k → ℕ) (hn : ∑ j, d j = n)
    (j : Fin k) (a : Fin (d j)) :
    (hyperErlangEquiv d hn ⟨j, a⟩).val = (∑ r ∈ Finset.Iio j, d r) + a.val := by
  change (finSigmaFinEquiv (⟨j, a⟩ : Σ r : Fin k, Fin (d r)) : ℕ) = _
  rw [finSigmaFinEquiv_apply]; congr 1
  exact Finset.sum_bij (fun (i : Fin j.val) _ ↦ Fin.castLE j.isLt.le i)
    (fun i _ ↦ Finset.mem_Iio.mpr (Fin.lt_def.mpr i.isLt))
    (fun i₁ _ i₂ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
    (fun r hr ↦ ⟨⟨r.val, Fin.lt_def.mp (Finset.mem_Iio.mp hr)⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Hyper-Erlang initial probability vector** on `Fin n`. -/
def hyperErlangAlpha {k n : ℕ} (d : Fin k → ℕ) (hn : ∑ j, d j = n) (ω : Fin k → ℝ) : Fin n → ℝ :=
  fun idx ↦ let s := (hyperErlangEquiv d hn).symm idx; ω s.1 * coxianAlpha (d s.1) s.2
theorem hyperErlangAlpha_def {k n : ℕ} (d : Fin k → ℕ) (hn : ∑ j, d j = n) (ω : Fin k → ℝ) :
    hyperErlangAlpha d hn ω = fun idx ↦
      let s := (hyperErlangEquiv d hn).symm idx; ω s.1 * coxianAlpha (d s.1) s.2 := rfl
@[simp, grind =] theorem hyperErlangAlpha_equiv_apply {k n : ℕ} (d : Fin k → ℕ)
    (hn : ∑ j, d j = n) (ω : Fin k → ℝ) (j : Fin k) (a : Fin (d j)) :
    hyperErlangAlpha d hn ω (hyperErlangEquiv d hn ⟨j, a⟩) = ω j * coxianAlpha (d j) a := by
  rw [hyperErlangAlpha_def]; dsimp only; rw [Equiv.symm_apply_apply]
theorem hyperErlangAlpha_equiv_zero {k n : ℕ} (d : Fin k → ℕ) (hn : ∑ j, d j = n)
    (ω : Fin k → ℝ) (j : Fin k) (hd : 0 < d j) :
    hyperErlangAlpha d hn ω (hyperErlangEquiv d hn ⟨j, ⟨0, hd⟩⟩) = ω j := by simp
theorem hyperErlangAlpha_equiv_of_ne_zero {k n : ℕ} (d : Fin k → ℕ) (hn : ∑ j, d j = n)
    (ω : Fin k → ℝ) (j : Fin k) {a : Fin (d j)} (ha : a.val ≠ 0) :
    hyperErlangAlpha d hn ω (hyperErlangEquiv d hn ⟨j, a⟩) = 0 := by
  rw [hyperErlangAlpha_equiv_apply]; simp [ha]

/-- When `∀ j, 0 < d j` and `IsProbVec ω`, `hyperErlangAlpha d hn ω` is a probability vector. -/
theorem isProbVec_hyperErlangAlpha {k n : ℕ} {d : Fin k → ℕ} (hd : ∀ j, 0 < d j)
    (hn : ∑ j, d j = n) {ω : Fin k → ℝ} (hω : IsProbVec ω) :
    IsProbVec (hyperErlangAlpha d hn ω) := by
  rw [isProbVec_iff]
  refine ⟨fun idx ↦ mul_nonneg (hω.nonneg _) ((isProbVec_coxianAlpha (hd _)).nonneg _), ?_⟩
  rw [← (hyperErlangEquiv d hn).sum_comp]
  simp only [hyperErlangAlpha_equiv_apply, Fintype.sum_sigma, ← Finset.mul_sum]
  simp_rw [(fun j ↦ (isProbVec_coxianAlpha (hd j)).sum_eq_one), mul_one]; exact hω.sum_eq_one

/-- **Hyper-Erlang block-diagonal subgenerator matrix** on `Fin n`. -/
def hyperErlangSubgenerator {k n : ℕ} (d : Fin k → ℕ) (lam : Fin k → ℝ) (hn : ∑ j, d j = n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.reindex (hyperErlangEquiv d hn) (hyperErlangEquiv d hn)
    (Matrix.blockDiagonal' fun j ↦ erlangSubgenerator (d j) (lam j))
theorem hyperErlangSubgenerator_def {k n : ℕ} (d : Fin k → ℕ) (lam : Fin k → ℝ)
    (hn : ∑ j, d j = n) : hyperErlangSubgenerator d lam hn =
      Matrix.reindex (hyperErlangEquiv d hn) (hyperErlangEquiv d hn)
        (Matrix.blockDiagonal' fun j ↦ erlangSubgenerator (d j) (lam j)) := rfl
@[simp, grind =] theorem hyperErlangSubgenerator_equiv_eq {k n : ℕ} (d : Fin k → ℕ)
    (lam : Fin k → ℝ) (hn : ∑ j, d j = n) (j : Fin k) (a b : Fin (d j)) :
    hyperErlangSubgenerator d lam hn
      (hyperErlangEquiv d hn ⟨j, a⟩) (hyperErlangEquiv d hn ⟨j, b⟩) =
      erlangSubgenerator (d j) (lam j) a b := by simp [hyperErlangSubgenerator_def]
theorem hyperErlangSubgenerator_equiv_ne {k n : ℕ} (d : Fin k → ℕ) (lam : Fin k → ℝ)
    (hn : ∑ j, d j = n) {j j' : Fin k} (hjj' : j ≠ j') (a : Fin (d j)) (b : Fin (d j')) :
    hyperErlangSubgenerator d lam hn
      (hyperErlangEquiv d hn ⟨j, a⟩) (hyperErlangEquiv d hn ⟨j', b⟩) = 0 := by
  simp [hyperErlangSubgenerator_def,
    Matrix.blockDiagonal'_apply_ne (fun r : Fin k ↦ erlangSubgenerator (d r) (lam r)) a b hjj']

/-- Squared-rate Hyper-Erlang subgenerator variant with `-(lam j ^ 2)` and `+(lam j ^ 2)`. -/
def hyperErlangSubgeneratorSq {k n : ℕ} (d : Fin k → ℕ) (lam : Fin k → ℝ) (hn : ∑ j, d j = n) :
    Matrix (Fin n) (Fin n) ℝ := hyperErlangSubgenerator d (fun j ↦ lam j ^ 2) hn
theorem hyperErlangSubgeneratorSq_def {k n : ℕ} (d : Fin k → ℕ) (lam : Fin k → ℝ)
    (hn : ∑ j, d j = n) :
    hyperErlangSubgeneratorSq d lam hn = hyperErlangSubgenerator d (fun j ↦ lam j ^ 2) hn := rfl

/-- Over `∀ j, 0 < lam j`, `hyperErlangSubgenerator` and `hyperErlangSubgeneratorSq` parameterize
the exact same family of matrices. -/
theorem setOf_hyperErlangSubgenerator_eq_sq {k n : ℕ} (d : Fin k → ℕ) (hn : ∑ j, d j = n) :
    {T | ∃ lam : Fin k → ℝ, (∀ j, 0 < lam j) ∧ hyperErlangSubgenerator d lam hn = T} =
      {T | ∃ lam : Fin k → ℝ, (∀ j, 0 < lam j) ∧ hyperErlangSubgeneratorSq d lam hn = T} := by
  ext T; simp only [mem_ofPred_eq, hyperErlangSubgeneratorSq_def]
  exact ⟨fun ⟨lam, hlam, hT⟩ ↦ ⟨fun j ↦ Real.sqrt (lam j), fun j ↦ Real.sqrt_pos.mpr (hlam j),
      hT ▸ congrArg (fun v ↦ hyperErlangSubgenerator d v hn)
        (funext fun j ↦ Real.sq_sqrt (hlam j).le)⟩,
    fun ⟨lam, hlam, hT⟩ ↦ ⟨fun j ↦ lam j ^ 2, fun j ↦ sq_pos_of_pos (hlam j), hT⟩⟩

/-- `hyperErlangSubgenerator d lam hn` is upper triangular (`BlockTriangular id`) on `Fin n`. -/
theorem isUpperTriangular_hyperErlangSubgenerator {k n : ℕ} (d : Fin k → ℕ) (lam : Fin k → ℝ)
    (hn : ∑ j, d j = n) : (hyperErlangSubgenerator d lam hn).BlockTriangular id := by
  intro idx₁ idx₂ hlt; change idx₂ < idx₁ at hlt
  obtain ⟨⟨j₁, a₁⟩, rfl⟩ := (hyperErlangEquiv d hn).surjective idx₁
  obtain ⟨⟨j₂, a₂⟩, rfl⟩ := (hyperErlangEquiv d hn).surjective idx₂
  by_cases hjj : j₁ = j₂
  · subst hjj; rw [hyperErlangSubgenerator_equiv_eq]
    have ha : a₂ < a₁ := by
      by_contra! hle
      have hv : (hyperErlangEquiv d hn ⟨j₁, a₁⟩).val ≤ (hyperErlangEquiv d hn ⟨j₁, a₂⟩).val := by
        simp [val_hyperErlangEquiv_apply, Fin.le_def.mp hle]
      exact not_le_of_gt (Fin.lt_def.mp hlt) hv
    exact isUpperTriangular_erlangSubgenerator (d j₁) (lam j₁) ha
  · exact hyperErlangSubgenerator_equiv_ne d lam hn hjj a₁ a₂

/-- Exact determinant of `hyperErlangSubgenerator d lam hn`: `∏ j : Fin k, (-lam j) ^ d j`. -/
@[simp] theorem det_hyperErlangSubgenerator {k n : ℕ} (d : Fin k → ℕ) (lam : Fin k → ℝ)
    (hn : ∑ j, d j = n) :
    (hyperErlangSubgenerator d lam hn).det = ∏ j : Fin k, (-lam j) ^ d j := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_hyperErlangSubgenerator d lam hn),
    ← (hyperErlangEquiv d hn).prod_comp]; simp [Fintype.prod_sigma]

/-- Blockwise exit rates of `hyperErlangSubgenerator` match the block Erlang exit rates. -/
theorem phExitRates_hyperErlangSubgenerator_equiv {k n : ℕ} (d : Fin k → ℕ) (lam : Fin k → ℝ)
    (hn : ∑ j, d j = n) (j : Fin k) (a : Fin (d j)) :
    phExitRates (hyperErlangSubgenerator d lam hn) (hyperErlangEquiv d hn ⟨j, a⟩) =
      phExitRates (erlangSubgenerator (d j) (lam j)) a := by
  rw [phExitRates_apply, phExitRates_apply, ← (hyperErlangEquiv d hn).sum_comp, Fintype.sum_sigma]
  congr 1; rw [Fintype.sum_eq_single j]
  · simp
  · intro j' hjj'; simp [hyperErlangSubgenerator_equiv_ne d lam hn hjj'.symm]

/-- Whenever `∀ j, 0 < lam j`, `hyperErlangSubgenerator d lam hn` is a valid subgenerator. -/
theorem isSubgenerator_hyperErlangSubgenerator {k n : ℕ} (d : Fin k → ℕ) {lam : Fin k → ℝ}
    (hn : ∑ j, d j = n) (hlam : ∀ j, 0 < lam j) :
    IsSubgenerator (hyperErlangSubgenerator d lam hn) := by
  rw [isSubgenerator_iff]
  refine ⟨Matrix.isMetzler_iff.mpr fun idx₁ idx₂ hne ↦ ?_, fun idx ↦ ?_, ?_⟩
  · obtain ⟨⟨j₁, a₁⟩, rfl⟩ := (hyperErlangEquiv d hn).surjective idx₁
    obtain ⟨⟨j₂, a₂⟩, rfl⟩ := (hyperErlangEquiv d hn).surjective idx₂
    by_cases hjj : j₁ = j₂
    · subst hjj; rw [hyperErlangSubgenerator_equiv_eq]
      exact (isSubgenerator_erlangSubgenerator (hlam j₁)).isMetzler.offDiag
        (fun h ↦ hne (by subst h; rfl))
    · rw [hyperErlangSubgenerator_equiv_ne d lam hn hjj a₁ a₂]
  · obtain ⟨⟨j, a⟩, rfl⟩ := (hyperErlangEquiv d hn).surjective idx
    have hexit := phExitRates_nonneg (isSubgenerator_erlangSubgenerator (hlam j)).row_sum_nonpos a
    rw [← phExitRates_hyperErlangSubgenerator_equiv d lam hn j a, phExitRates_apply] at hexit
    linarith
  · rw [det_hyperErlangSubgenerator]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (neg_ne_zero.mpr (hlam j).ne')

/-- Every valid Hyper-Erlang parameter pair `(ω, lam)` with `∀ j, 0 < d j` defines a Markovian
phase-type representation on `Fin n`. -/
theorem IsHyperErlangParams.isMarkovianPH {k n : ℕ} {d : Fin k → ℕ} (hd : ∀ j, 0 < d j)
    (hn : ∑ j, d j = n) {ω lam : Fin k → ℝ} (h : IsHyperErlangParams ω lam) :
    IsMarkovianPH (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn) :=
  isMarkovianPH_iff.mpr ⟨isProbVec_hyperErlangAlpha hd hn h.isProbVec,
    isSubgenerator_hyperErlangSubgenerator d hn h.lam_pos⟩

/-- Every valid Hyper-Erlang parameter pair `(ω, lam)` with `∀ j, 0 < d j` also defines a Markovian
phase-type representation under squared branch rates `hyperErlangSubgeneratorSq`. -/
theorem IsHyperErlangParams.isMarkovianPH_sq {k n : ℕ} {d : Fin k → ℕ} (hd : ∀ j, 0 < d j)
    (hn : ∑ j, d j = n) {ω lam : Fin k → ℝ} (h : IsHyperErlangParams ω lam) :
    IsMarkovianPH (hyperErlangAlpha d hn ω) (hyperErlangSubgeneratorSq d lam hn) :=
  IsHyperErlangParams.isMarkovianPH hd hn ⟨h.isProbVec, fun j ↦ sq_pos_of_pos (h.lam_pos j)⟩

/-- Block-diagonal decomposition of `NormedSpace.exp (x • hyperErlangSubgenerator d lam hn)`. -/
theorem exp_smul_hyperErlangSubgenerator {k n : ℕ} (d : Fin k → ℕ) (lam : Fin k → ℝ)
    (hn : ∑ j, d j = n) (x : ℝ) :
    NormedSpace.exp (x • hyperErlangSubgenerator d lam hn) =
      Matrix.reindex (hyperErlangEquiv d hn) (hyperErlangEquiv d hn)
        (Matrix.blockDiagonal' fun j ↦ NormedSpace.exp (x • erlangSubgenerator (d j) (lam j))) := by
  let g := Matrix.reindexAlgEquiv ℝ ℝ (hyperErlangEquiv d hn)
  have hpow : ∀ m : ℕ, (x • hyperErlangSubgenerator d lam hn) ^ m =
      g (Matrix.blockDiagonal' fun j ↦ (x • erlangSubgenerator (d j) (lam j)) ^ m) := fun m ↦ by
    have hsmul : x • hyperErlangSubgenerator d lam hn =
        g (Matrix.blockDiagonal' fun j ↦ x • erlangSubgenerator (d j) (lam j)) := by
      change x • g (Matrix.blockDiagonal' fun j ↦ erlangSubgenerator (d j) (lam j)) = _
      rw [← map_smul, ← Matrix.blockDiagonal'_smul]; rfl
    rw [hsmul, ← map_pow, ← Matrix.blockDiagonal'_pow]; rfl
  ext idx₁ idx₂
  obtain ⟨⟨j₁, a₁⟩, rfl⟩ := (hyperErlangEquiv d hn).surjective idx₁
  obtain ⟨⟨j₂, a₂⟩, rfl⟩ := (hyperErlangEquiv d hn).surjective idx₂
  rw [exp_apply_eq_tsum]; simp_rw [hpow]
  by_cases hjj : j₁ = j₂
  · subst hjj
    simp only [g, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_eq]
    exact (exp_apply_eq_tsum (x • erlangSubgenerator (d j₁) (lam j₁)) a₁ a₂).symm
  · simp only [g, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply,
      Matrix.blockDiagonal'_apply_ne
        (fun j : Fin k ↦ (x • erlangSubgenerator (d j) (lam j)) ^ _) a₁ a₂ hjj,
      Matrix.blockDiagonal'_apply_ne
        (fun j : Fin k ↦ NormedSpace.exp (x • erlangSubgenerator (d j) (lam j))) a₁ a₂ hjj,
      mul_zero, tsum_zero]

private lemma hyperErlang_block_bilinear {k n : ℕ} (d : Fin k → ℕ) (hn : ∑ j, d j = n)
    (ω : Fin k → ℝ) (B : ∀ j : Fin k, Matrix (Fin (d j)) (Fin (d j)) ℝ) (u : Fin n → ℝ) :
    (hyperErlangAlpha d hn ω ᵥ*
        Matrix.reindex (hyperErlangEquiv d hn) (hyperErlangEquiv d hn)
          (Matrix.blockDiagonal' B)) ⬝ᵥ u =
      ∑ j : Fin k,
        ω j * ((coxianAlpha (d j) ᵥ* B j) ⬝ᵥ fun b ↦ u (hyperErlangEquiv d hn ⟨j, b⟩)) := by
  rw [dotProduct, ← (hyperErlangEquiv d hn).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hvec : ∀ b : Fin (d j),
      (hyperErlangAlpha d hn ω ᵥ*
        Matrix.reindex (hyperErlangEquiv d hn) (hyperErlangEquiv d hn)
          (Matrix.blockDiagonal' B)) (hyperErlangEquiv d hn ⟨j, b⟩) =
        ω j * (coxianAlpha (d j) ᵥ* B j) b := fun b ↦ by
    rw [Matrix.vecMul, dotProduct, ← (hyperErlangEquiv d hn).sum_comp, Fintype.sum_sigma,
      Fintype.sum_eq_single j]
    · simp only [hyperErlangAlpha_equiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_eq, Matrix.vecMul, dotProduct,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    · intro j' hjj'
      exact Finset.sum_eq_zero fun a _ ↦ by simp [Matrix.blockDiagonal'_apply_ne B a b hjj']
  simp_rw [hvec, mul_assoc, ← Finset.mul_sum]; rfl

/-- **Hyper-Erlang Survival Mixture Formula on `[0, ∞)`**. -/
theorem phSurvival_hyperErlang_of_nonneg {k n : ℕ} (d : Fin k → ℕ) (hn : ∑ j, d j = n)
    (ω lam : Fin k → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    phSurvival (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn) x =
      ∑ j : Fin k, ω j * phSurvival (coxianAlpha (d j)) (erlangSubgenerator (d j) (lam j)) x := by
  rw [phSurvival_of_nonneg _ _ hx, exp_smul_hyperErlangSubgenerator, hyperErlang_block_bilinear]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [phSurvival_of_nonneg _ _ hx]; rfl

/-- Global survival mixture identity on all `x : ℝ` whenever `IsHyperErlangParams ω lam`. -/
theorem IsHyperErlangParams.phSurvival_hyperErlang {k n : ℕ} (d : Fin k → ℕ) (hn : ∑ j, d j = n)
    {ω lam : Fin k → ℝ} (h : IsHyperErlangParams ω lam) (x : ℝ) :
    phSurvival (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn) x =
      ∑ j : Fin k, ω j * phSurvival (coxianAlpha (d j)) (erlangSubgenerator (d j) (lam j)) x := by
  by_cases hx : 0 ≤ x
  · exact phSurvival_hyperErlang_of_nonneg d hn ω lam hx
  · simp_rw [phSurvival_of_neg _ _ (not_le.mp hx), mul_one]; exact h.isProbVec.sum_eq_one.symm

/-- **Hyper-Erlang CDF Mixture Formula** for `IsHyperErlangParams ω lam`. -/
theorem IsHyperErlangParams.phCDF_hyperErlang {k n : ℕ} (d : Fin k → ℕ) (hn : ∑ j, d j = n)
    {ω lam : Fin k → ℝ} (h : IsHyperErlangParams ω lam) (x : ℝ) :
    phCDF (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn) x =
      ∑ j : Fin k, ω j * phCDF (coxianAlpha (d j)) (erlangSubgenerator (d j) (lam j)) x := by
  have hcdf : ∀ {m : ℕ} (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ),
      phCDF α T x = 1 - phSurvival α T x := fun α T ↦ by linarith [phCDF_add_phSurvival α T x]
  simp_rw [hcdf, mul_sub, mul_one, Finset.sum_sub_distrib, h.isProbVec.sum_eq_one,
    h.phSurvival_hyperErlang d hn x]

/-- **Hyper-Erlang Density Mixture Formula** on all `x : ℝ`. -/
theorem phDensity_hyperErlang {k n : ℕ} (d : Fin k → ℕ) (hn : ∑ j, d j = n)
    (ω lam : Fin k → ℝ) (x : ℝ) :
    phDensity (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn) x =
      ∑ j : Fin k, ω j * phDensity (coxianAlpha (d j)) (erlangSubgenerator (d j) (lam j)) x := by
  by_cases hx : 0 < x
  · rw [phDensity_of_pos _ _ hx, exp_smul_hyperErlangSubgenerator, hyperErlang_block_bilinear]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [phDensity_of_pos _ _ hx]; simp_rw [phExitRates_hyperErlangSubgenerator_equiv d lam hn j]
  · simp [phDensity_of_nonpos _ _ (not_lt.mp hx)]

/-- The **$i$-th raw moment of a Hyper-Erlang representation**
$\mu^H_i(\bm{\omega}, \bm{\lambda}) = i! (-1)^i \bm{\alpha} \bm{T}^{-i} \mathds{1}_n$. -/
noncomputable def hyperErlangMoment {k n : ℕ} (d : Fin k → ℕ) (hn : ∑ j, d j = n)
    (ω lam : Fin k → ℝ) (i : ℕ) : ℝ :=
  phMatrixMoment (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn) i
theorem hyperErlangMoment_def {k n : ℕ} (d : Fin k → ℕ) (hn : ∑ j, d j = n)
    (ω lam : Fin k → ℝ) (i : ℕ) : hyperErlangMoment d hn ω lam i =
      phMatrixMoment (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn) i := rfl

private lemma neg_hyperErlangSubgenerator_inv_pow {k n : ℕ} (d : Fin k → ℕ) {lam : Fin k → ℝ}
    (hn : ∑ j, d j = n) (hlam : ∀ j, lam j ≠ 0) (i : ℕ) :
    (-hyperErlangSubgenerator d lam hn)⁻¹ ^ i =
      Matrix.reindex (hyperErlangEquiv d hn) (hyperErlangEquiv d hn)
        (Matrix.blockDiagonal' fun j ↦ (-erlangSubgenerator (d j) (lam j))⁻¹ ^ i) := by
  let g := Matrix.reindexAlgEquiv ℝ ℝ (hyperErlangEquiv d hn)
  have hinv : (-hyperErlangSubgenerator d lam hn)⁻¹ =
      g (Matrix.blockDiagonal' fun j ↦ (-erlangSubgenerator (d j) (lam j))⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    have hneg : -hyperErlangSubgenerator d lam hn =
        g (Matrix.blockDiagonal' fun j ↦ -erlangSubgenerator (d j) (lam j)) := by
      change -(g (Matrix.blockDiagonal' fun j ↦ erlangSubgenerator (d j) (lam j))) = _
      rw [← map_neg, ← Matrix.blockDiagonal'_neg]; rfl
    rw [hneg, ← map_mul, ← Matrix.blockDiagonal'_mul]
    have h1 : (fun j ↦ -erlangSubgenerator (d j) (lam j) *
        (-erlangSubgenerator (d j) (lam j))⁻¹) = 1 := by
      ext j p q; let E := erlangSubgenerator (d j) (lam j)
      have hdet : IsUnit (-E).det := by
        rw [show -E = (-1 : ℝ) • E by simp, Matrix.det_smul, det_erlangSubgenerator]
        exact (IsUnit.pow _ (IsUnit.mk0 (-1 : ℝ) (by norm_num))).mul
          (IsUnit.pow _ (IsUnit.mk0 (-lam j) (neg_ne_zero.mpr (hlam j))))
      rw [Matrix.mul_nonsing_inv _ hdet, Pi.one_apply]
    rw [h1, Matrix.blockDiagonal'_one, map_one]
  rw [hinv, ← map_pow, ← Matrix.blockDiagonal'_pow]; rfl

/-- Mixture decomposition of `hyperErlangMoment` across the `k` Erlang blocks (`∀ j, lam j ≠ 0`). -/
theorem hyperErlangMoment_eq_sum {k n : ℕ} (d : Fin k → ℕ) (hn : ∑ j, d j = n)
    (ω : Fin k → ℝ) {lam : Fin k → ℝ} (hlam : ∀ j, lam j ≠ 0) (i : ℕ) :
    hyperErlangMoment d hn ω lam i =
      ∑ j : Fin k,
        ω j * phMatrixMoment (coxianAlpha (d j)) (erlangSubgenerator (d j) (lam j)) i := by
  rw [hyperErlangMoment_def, phMatrixMoment_eq_neg_inv_pow,
    neg_hyperErlangSubgenerator_inv_pow d hn hlam i, hyperErlang_block_bilinear, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [phMatrixMoment_eq_neg_inv_pow]
    change (i.factorial : ℝ) * (ω j * ((coxianAlpha (d j) ᵥ* _) ⬝ᵥ onesVec (d j))) = _; ring

/-- **Exact Combinatorial Hyper-Erlang Raw Moment Formula**: for `∀ j, 0 < d j` and
`∀ j, 0 < lam j`, `phMatrixMoment (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn) i =
i! * ∑ j, ω j * choose(d j + i - 1, i) * (lam j)⁻¹ ^ i`. -/
theorem phMatrixMoment_hyperErlang {k n : ℕ} {d : Fin k → ℕ} (hd : ∀ j, 0 < d j)
    (hn : ∑ j, d j = n) (ω : Fin k → ℝ) {lam : Fin k → ℝ} (hlam : ∀ j, 0 < lam j) (i : ℕ) :
    phMatrixMoment (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn) i =
      (i.factorial : ℝ) * ∑ j : Fin k, ω j * ((d j + i - 1).choose i : ℝ) * (lam j)⁻¹ ^ i := by
  rw [← hyperErlangMoment_def, hyperErlangMoment_eq_sum d hn ω (fun j ↦ (hlam j).ne') i,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [phMatrixMoment_erlang (hd j) (hlam j) i]; ring

end HyperErlangRepresentation

/-! ### 3. Unconstrained Re-parametrization $\psi$, Exact Image, Counterexamples, and Loss -/

section UnconstrainedReparametrization

/-- **Unconstrained Hyper-Erlang parameter domain** $\mathbb{R}^k \times (\mathbb{R} \setminus
\{0\})^k$. -/
def hyperErlangParamDomain (k : ℕ) : Set ((Fin k → ℝ) × (Fin k → ℝ)) := {q | ∀ j, q.2 j ≠ 0}
theorem hyperErlangParamDomain_def (k : ℕ) :
    hyperErlangParamDomain k = {q : (Fin k → ℝ) × (Fin k → ℝ) | ∀ j, q.2 j ≠ 0} := rfl
@[simp, grind =] theorem mem_hyperErlangParamDomain_iff {k : ℕ} {q : (Fin k → ℝ) × (Fin k → ℝ)} :
    q ∈ hyperErlangParamDomain k ↔ ∀ j, q.2 j ≠ 0 := Iff.rfl
theorem hyperErlangParamDomain_nonempty (k : ℕ) : (hyperErlangParamDomain k).Nonempty :=
  ⟨(0, fun _ ↦ 1), fun _ ↦ one_ne_zero⟩

/-- `hyperErlangParamDomain k` is an open subset of `ℝ^k × ℝ^k`. -/
theorem isOpen_hyperErlangParamDomain (k : ℕ) : IsOpen (hyperErlangParamDomain k) := by
  rw [show hyperErlangParamDomain k =
      ⋂ j : Fin k, {q : (Fin k → ℝ) × (Fin k → ℝ) | q.2 j ≠ 0} by ext; simp]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_ne_fun ((continuous_apply j).comp continuous_snd) continuous_const

/-- Mixture-weight component $\psi_\omega(\bm{\beta}, \bm{\delta}) = \mathrm{softmax}(\bm{\beta})$.
-/
noncomputable def psiOmega {k : ℕ} (β _δ : Fin k → ℝ) : Fin k → ℝ :=
  (Finset.univ : Finset (Fin k)).softmax β
theorem psiOmega_def {k : ℕ} (β δ : Fin k → ℝ) :
    psiOmega β δ = (Finset.univ : Finset (Fin k)).softmax β := rfl
@[simp, grind =] theorem psiOmega_apply {k : ℕ} (β δ : Fin k → ℝ) (j : Fin k) :
    psiOmega β δ j = (Finset.univ : Finset (Fin k)).softmax β j := rfl
theorem psiOmega_pos {k : ℕ} (β δ : Fin k → ℝ) (j : Fin k) : 0 < psiOmega β δ j :=
  Finset.softmax_pos ⟨j, Finset.mem_univ j⟩ β j
theorem isProbVec_psiOmega {k : ℕ} (hk : 0 < k) (β δ : Fin k → ℝ) : IsProbVec (psiOmega β δ) :=
  isProbVec_iff.mpr
    ⟨fun j ↦ (psiOmega_pos β δ j).le, Finset.sum_softmax ⟨⟨0, hk⟩, Finset.mem_univ _⟩ β⟩

/-- Branch-rate component $\psi_\lambda(\bm{\beta}, \bm{\delta})_j = \delta_j^2$. -/
def psiLambda {k : ℕ} (_β δ : Fin k → ℝ) : Fin k → ℝ := fun j ↦ δ j ^ 2
theorem psiLambda_def {k : ℕ} (β δ : Fin k → ℝ) : psiLambda β δ = fun j ↦ δ j ^ 2 := rfl
@[simp, grind =] theorem psiLambda_apply {k : ℕ} (β δ : Fin k → ℝ) (j : Fin k) :
    psiLambda β δ j = δ j ^ 2 := rfl

/-- Bundled **Hyper-Erlang re-parametrization map**
$\psi(\bm{\beta}, \bm{\delta}) = (\psi_\omega(\bm{\beta}, \bm{\delta}),
\psi_\lambda(\bm{\beta}, \bm{\delta}))$. -/
noncomputable def psiMap {k : ℕ} (q : (Fin k → ℝ) × (Fin k → ℝ)) :
    (Fin k → ℝ) × (Fin k → ℝ) := (psiOmega q.1 q.2, psiLambda q.1 q.2)
theorem psiMap_def {k : ℕ} (q : (Fin k → ℝ) × (Fin k → ℝ)) :
    psiMap q = (psiOmega q.1 q.2, psiLambda q.1 q.2) := rfl
@[simp, grind =] theorem psiMap_fst {k : ℕ} (q : (Fin k → ℝ) × (Fin k → ℝ)) :
    (psiMap q).1 = psiOmega q.1 q.2 := rfl
@[simp, grind =] theorem psiMap_snd {k : ℕ} (q : (Fin k → ℝ) × (Fin k → ℝ)) :
    (psiMap q).2 = psiLambda q.1 q.2 := rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `psiMap`. -/
theorem contDiff_psiMap {k : ℕ} : ContDiff ℝ ⊤ (psiMap (k := k)) := by
  refine ContDiff.prodMk ?_ (contDiff_pi.mpr fun j ↦
    ((contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) j).comp contDiff_snd).pow 2)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [show (fun q : (Fin 0 → ℝ) × (Fin 0 → ℝ) ↦ psiOmega q.1 q.2) = fun _ ↦ 0 from
      funext fun q ↦ Finset.softmax_empty q.1]; exact contDiff_const
  · have hs : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    refine contDiff_pi.mpr fun j ↦ ?_
    rw [show (fun q : (Fin k → ℝ) × (Fin k → ℝ) ↦ psiOmega q.1 q.2 j) =
      fun q ↦ Real.exp (q.1 j) / ∑ i : Fin k, Real.exp (q.1 i) from
      funext fun q ↦ Finset.softmax_apply Finset.univ q.1 j]
    have hentry : ∀ i : Fin k, ContDiff ℝ ⊤ (fun q : (Fin k → ℝ) × (Fin k → ℝ) ↦ q.1 i) :=
      fun i ↦ (contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) i).comp contDiff_fst
    exact ((hentry j).exp).div (ContDiff.sum fun i _ ↦ (hentry i).exp)
      fun q ↦ (Finset.sum_exp_pos hs q.1).ne'

/-- Explicit right-inverse $(\log \bm{\omega}, \sqrt{\bm{\lambda}})$ of `psiMap` on strictly
interior Hyper-Erlang parameters. -/
noncomputable def psiRightInv {k : ℕ} (ω lam : Fin k → ℝ) : (Fin k → ℝ) × (Fin k → ℝ) :=
  (fun j ↦ Real.log (ω j), fun j ↦ Real.sqrt (lam j))
theorem psiRightInv_def {k : ℕ} (ω lam : Fin k → ℝ) :
    psiRightInv ω lam = (fun j ↦ Real.log (ω j), fun j ↦ Real.sqrt (lam j)) := rfl
@[simp, grind =] theorem psiRightInv_fst_apply {k : ℕ} (ω lam : Fin k → ℝ) (j : Fin k) :
    (psiRightInv ω lam).1 j = Real.log (ω j) := rfl
@[simp, grind =] theorem psiRightInv_snd_apply {k : ℕ} (ω lam : Fin k → ℝ) (j : Fin k) :
    (psiRightInv ω lam).2 j = Real.sqrt (lam j) := rfl

/-- For strictly interior Hyper-Erlang parameters, `psiRightInv ω lam` lies in
`hyperErlangParamDomain k`. -/
theorem IsInteriorHyperErlangParams.psiRightInv_mem_hyperErlangParamDomain {k : ℕ}
    {ω lam : Fin k → ℝ} (h : IsInteriorHyperErlangParams ω lam) :
    psiRightInv ω lam ∈ hyperErlangParamDomain k := fun j ↦ (Real.sqrt_pos.mpr (h.2.2 j)).ne'

/-- Right-inverse identity `psiMap (psiRightInv ω lam) = (ω, lam)` on interior Hyper-Erlang
parameters. -/
theorem IsInteriorHyperErlangParams.psiMap_psiRightInv {k : ℕ}
    {ω lam : Fin k → ℝ} (h : IsInteriorHyperErlangParams ω lam) :
    psiMap (psiRightInv ω lam) = (ω, lam) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ by simp [Real.sq_sqrt (h.2.2 j).le])
  rw [psiMap_fst, psiOmega_apply, Finset.softmax_apply]
  simp_rw [psiRightInv_fst_apply, fun i ↦ Real.exp_log (h.1 i)]; rw [h.2.1, div_one]

/-- Every point in `hyperErlangParamDomain k` (`0 < k`) maps under `psiMap` to strictly interior
Hyper-Erlang parameters. -/
theorem isInteriorHyperErlangParams_of_mem_hyperErlangParamDomain {k : ℕ} (hk : 0 < k)
    {q : (Fin k → ℝ) × (Fin k → ℝ)} (hq : q ∈ hyperErlangParamDomain k) :
    IsInteriorHyperErlangParams (psiMap q).1 (psiMap q).2 :=
  ⟨fun j ↦ psiOmega_pos q.1 q.2 j,
    Finset.sum_softmax ⟨⟨0, hk⟩, Finset.mem_univ _⟩ q.1, fun j ↦ sq_pos_of_ne_zero (hq j)⟩

/-- **Exact Image Characterization of $\psi$**: for `0 < k`,
`psiMap '' hyperErlangParamDomain k = {r | IsInteriorHyperErlangParams r.1 r.2}`. -/
theorem image_psiMap_hyperErlangParamDomain {k : ℕ} (hk : 0 < k) :
    psiMap '' hyperErlangParamDomain k = {r | IsInteriorHyperErlangParams r.1 r.2} := by
  refine Subset.antisymm ?_ fun r hr ↦
    ⟨psiRightInv r.1 r.2, hr.psiRightInv_mem_hyperErlangParamDomain, hr.psiMap_psiRightInv⟩
  rintro _ ⟨q, hq, rfl⟩; exact isInteriorHyperErlangParams_of_mem_hyperErlangParamDomain hk hq

/-- **Forward Soundness of $\psi$**: for `0 < k`, every image point of `hyperErlangParamDomain k`
under `psiMap` satisfies `IsHyperErlangParams`. -/
theorem isHyperErlangParams_of_mem_image_psiMap {k : ℕ} (hk : 0 < k)
    {r : (Fin k → ℝ) × (Fin k → ℝ)} (hr : r ∈ psiMap '' hyperErlangParamDomain k) :
    IsHyperErlangParams r.1 r.2 := by
  rw [image_psiMap_hyperErlangParamDomain hk] at hr; exact hr.isHyperErlangParams

/-- Block-size vector `![2, 2, 2]` (`n = 6, k = 3 ≤ 6 / 2`) for the boundary counterexample. -/
def hyperErlangZeroOmegaBlocks : Fin 3 → ℕ := ![2, 2, 2]
/-- Boundary mixture-weight vector `![1 / 2, 1 / 2, 0]` on `Fin 3`. -/
noncomputable def hyperErlangZeroOmegaCounterexampleOmega : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
/-- Positive branch-rate vector `![1, 2, 3]` on `Fin 3`. -/
def hyperErlangZeroOmegaCounterexampleLam : Fin 3 → ℝ := ![1, 2, 3]

/-- `(![1 / 2, 1 / 2, 0], ![1, 2, 3])` satisfies `IsStrictHyperErlangParams`. -/
theorem isStrictHyperErlangParams_hyperErlangZeroOmegaCounterexample :
    IsStrictHyperErlangParams hyperErlangZeroOmegaCounterexampleOmega
      hyperErlangZeroOmegaCounterexampleLam := by
  rw [isStrictHyperErlangParams_iff]
  refine ⟨fun j ↦ by fin_cases j <;> norm_num [hyperErlangZeroOmegaCounterexampleOmega], ?_,
    fun j ↦ by fin_cases j <;> norm_num [hyperErlangZeroOmegaCounterexampleLam]⟩
  simp [Fin.sum_univ_three, hyperErlangZeroOmegaCounterexampleOmega]; norm_num

/-- **Boundary Non-Surjectivity Counterexample on `Fin 3`**: `(![1 / 2, 1 / 2, 0], ![1, 2, 3])`
satisfies `IsStrictHyperErlangParams` yet lies outside `psiMap '' hyperErlangParamDomain 3`. -/
theorem hyperErlangZeroOmegaCounterexample_notMem_image_psiMap :
    (hyperErlangZeroOmegaCounterexampleOmega, hyperErlangZeroOmegaCounterexampleLam) ∉
      psiMap '' hyperErlangParamDomain 3 := by
  rw [image_psiMap_hyperErlangParamDomain (by decide), mem_ofPred_eq]
  intro hint; have hpos := hint.1 2; simp [hyperErlangZeroOmegaCounterexampleOmega] at hpos

/-- **Single-Block ($k = 1$) Emptiness of Strict Mixture Upper Bounds**: at `k = 1`, no pair
`(ω, lam)` satisfies both `ω 0 < 1` and `∑ j : Fin 1, ω j = 1`. -/
theorem setOf_isStrictHyperErlangParams_fin_one_eq_empty :
    {r : (Fin 1 → ℝ) × (Fin 1 → ℝ) | IsStrictHyperErlangParams r.1 r.2} = ∅ := by
  ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro hr; have hsum : r.1 0 = 1 := by simpa using hr.2.1
  linarith [(hr.1 0).2]

/-- At `k = 1`, `psiMap '' hyperErlangParamDomain 1 = {r | r.1 0 = 1 ∧ 0 < r.2 0}` is nonempty. -/
theorem image_psiMap_hyperErlangParamDomain_fin_one :
    psiMap '' hyperErlangParamDomain 1 =
      {r : (Fin 1 → ℝ) × (Fin 1 → ℝ) | r.1 0 = 1 ∧ 0 < r.2 0} ∧
    (psiMap '' hyperErlangParamDomain 1).Nonempty := by
  refine ⟨?_, (hyperErlangParamDomain_nonempty 1).image psiMap⟩
  rw [image_psiMap_hyperErlangParamDomain Nat.one_pos]
  ext r; rw [mem_ofPred_eq, mem_ofPred_eq, isInteriorHyperErlangParams_iff]
  simp only [Fin.forall_fin_one, Fin.sum_univ_one]
  exact ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨by linarith [h.1], h.1, h.2⟩⟩

/-- **Closure Density of the $\psi$-Image**: every `IsHyperErlangParams ω lam` lies in
`closure (psiMap '' hyperErlangParamDomain k)`. -/
theorem IsHyperErlangParams.mem_closure_image_psiMap {k : ℕ} {ω lam : Fin k → ℝ}
    (h : IsHyperErlangParams ω lam) : (ω, lam) ∈ closure (psiMap '' hyperErlangParamDomain k) := by
  have hk : 0 < k := h.pos_k
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let ωSeq : ℕ → Fin k → ℝ :=
    fun m j ↦ (1 - ((m : ℝ) + 2)⁻¹) * ω j + ((m : ℝ) + 2)⁻¹ * (k : ℝ)⁻¹
  have hmem : ∀ m : ℕ, (ωSeq m, lam) ∈ psiMap '' hyperErlangParamDomain k := fun m ↦ by
    rw [image_psiMap_hyperErlangParamDomain hk, mem_ofPred_eq, isInteriorHyperErlangParams_iff]
    have hm2_ge : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    refine ⟨fun j ↦ ?_, ?_, h.lam_pos⟩
    · have h1 : 0 ≤ (1 - ((m : ℝ) + 2)⁻¹) * ω j :=
        mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hm2_ge)) (h.isProbVec.nonneg j)
      have h2 : 0 < ((m : ℝ) + 2)⁻¹ * (k : ℝ)⁻¹ :=
        mul_pos (inv_pos.mpr hm2_pos) (inv_pos.mpr hk_pos)
      dsimp [ωSeq]; linarith
    · dsimp [ωSeq]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, h.isProbVec.sum_eq_one, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_comm (k : ℝ), mul_assoc, mul_inv_cancel₀ hk_pos.ne', mul_one]; ring
  have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend : Tendsto (fun m : ℕ ↦ (ωSeq m, lam)) atTop (𝓝 (ω, lam)) :=
    (tendsto_pi_nhds.mpr fun j ↦ by
      simpa [ωSeq] using ((tendsto_const_nhds (x := (1 : ℝ)).sub hinv).mul_const (ω j)).add
        (hinv.mul_const (k : ℝ)⁻¹)).prodMk_nhds tendsto_const_nhds
  exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

/-- **Unconstrained Hyper-Erlang Moment-Fitting Objective**. -/
noncomputable def unconstrainedHyperErlangMomentLoss {k n l : ℕ}
    (d : Fin k → ℕ) (hn : ∑ j, d j = n) (w m : Fin l → ℝ) (β δ : Fin k → ℝ) : ℝ :=
  ∑ idx : Fin l,
    w idx * (hyperErlangMoment d hn (psiOmega β δ) (psiLambda β δ) (idx.val + 1) - m idx) ^ 2
theorem unconstrainedHyperErlangMomentLoss_def {k n l : ℕ}
    (d : Fin k → ℕ) (hn : ∑ j, d j = n) (w m : Fin l → ℝ) (β δ : Fin k → ℝ) :
    unconstrainedHyperErlangMomentLoss d hn w m β δ =
      ∑ idx : Fin l, w idx *
        (hyperErlangMoment d hn (psiOmega β δ) (psiLambda β δ) (idx.val + 1) - m idx) ^ 2 := rfl
@[simp, grind =] theorem unconstrainedHyperErlangMomentLoss_eq_momentFitLoss {k n l : ℕ}
    (d : Fin k → ℕ) (hn : ∑ j, d j = n) (w m : Fin l → ℝ) (β δ : Fin k → ℝ) :
    unconstrainedHyperErlangMomentLoss d hn w m β δ =
      momentFitLoss w m (hyperErlangAlpha d hn (psiOmega β δ))
        (hyperErlangSubgenerator d (psiLambda β δ) hn) := by
  simp [unconstrainedHyperErlangMomentLoss_def, momentFitLoss_def, hyperErlangMoment_def]
/-- Nonnegativity of `unconstrainedHyperErlangMomentLoss` whenever `∀ idx, 0 ≤ w idx`. -/
theorem unconstrainedHyperErlangMomentLoss_nonneg {k n l : ℕ} (d : Fin k → ℕ)
    (hn : ∑ j, d j = n) {w m : Fin l → ℝ} (hw : ∀ idx, 0 ≤ w idx) (β δ : Fin k → ℝ) :
    0 ≤ unconstrainedHyperErlangMomentLoss d hn w m β δ := by
  rw [unconstrainedHyperErlangMomentLoss_eq_momentFitLoss]; exact momentFitLoss_nonneg hw _ _

private lemma contDiffAt_hyperErlangMomentFitLoss {k n l : ℕ} (d : Fin k → ℕ)
    (hn : ∑ j, d j = n) (w m : Fin l → ℝ) {r : (Fin k → ℝ) × (Fin k → ℝ)}
    (hr : ∀ j, r.2 j ≠ 0) :
    ContDiffAt ℝ ⊤ (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
      momentFitLoss w m (hyperErlangAlpha d hn p.1) (hyperErlangSubgenerator d p.2 hn)) r := by
  have hemb : ContDiff ℝ ⊤ (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
      (hyperErlangAlpha d hn p.1, hyperErlangSubgenerator d p.2 hn)) := by
    refine ContDiff.prodMk
      (contDiff_pi.mpr fun _ ↦
        (((contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) _).comp contDiff_fst).mul contDiff_const))
      (contDiff_pi.mpr fun idx₁ ↦ contDiff_pi.mpr fun idx₂ ↦ ?_)
    obtain ⟨⟨j₁, a₁⟩, rfl⟩ := (hyperErlangEquiv d hn).surjective idx₁
    obtain ⟨⟨j₂, a₂⟩, rfl⟩ := (hyperErlangEquiv d hn).surjective idx₂
    by_cases hjj : j₁ = j₂
    · subst hjj; simp only [hyperErlangSubgenerator_equiv_eq]
      have hc : ContDiff ℝ ⊤ (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ p.2 j₁) :=
        (contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) j₁).comp contDiff_snd
      by_cases hab : a₁ = a₂
      · subst hab; simp only [erlangSubgenerator_diag]; exact hc.neg
      · by_cases hsucc : a₂.val = a₁.val + 1
        · simp only [erlangSubgenerator_of_val_eq_succ (d j₁) _ hsucc]; exact hc
        · simp only [erlangSubgenerator_of_ne (d j₁) _ hab hsucc]; exact contDiff_const
    · simp only [hyperErlangSubgenerator_equiv_ne d _ hn hjj a₁ a₂]; exact contDiff_const
  have hdet : (hyperErlangSubgenerator d r.2 hn).det ≠ 0 := by
    rw [det_hyperErlangSubgenerator]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (neg_ne_zero.mpr (hr j))
  change ContDiffAt ℝ ⊤
    ((fun q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ momentFitLoss w m q.1 q.2) ∘
      fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
        (hyperErlangAlpha d hn p.1, hyperErlangSubgenerator d p.2 hn)) r
  exact ContDiffAt.comp r
    (contDiffAt_momentFitLoss w m
      (q := (hyperErlangAlpha d hn r.1, hyperErlangSubgenerator d r.2 hn)) hdet) hemb.contDiffAt

/-- **Smoothness (`ContDiffOn ℝ ⊤`) of `unconstrainedHyperErlangMomentLoss`** on
`hyperErlangParamDomain k`. -/
theorem contDiffOn_unconstrainedHyperErlangMomentLoss {k n l : ℕ}
    (d : Fin k → ℕ) (hn : ∑ j, d j = n) (w m : Fin l → ℝ) :
    ContDiffOn ℝ ⊤ (fun q : (Fin k → ℝ) × (Fin k → ℝ) ↦
      unconstrainedHyperErlangMomentLoss d hn w m q.1 q.2) (hyperErlangParamDomain k) := by
  intro q hq
  rw [show (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
      unconstrainedHyperErlangMomentLoss d hn w m p.1 p.2) =
      (fun r : (Fin k → ℝ) × (Fin k → ℝ) ↦
        momentFitLoss w m (hyperErlangAlpha d hn r.1) (hyperErlangSubgenerator d r.2 hn)) ∘
      psiMap from funext fun p ↦ by simp]
  exact (ContDiffAt.comp q
    (contDiffAt_hyperErlangMomentFitLoss d hn w m (fun j ↦ pow_ne_zero 2 (hq j)))
    contDiff_psiMap.contDiffAt).contDiffWithinAt

/-- **Differentiability of `unconstrainedHyperErlangMomentLoss`** on `hyperErlangParamDomain k`. -/
theorem differentiableOn_unconstrainedHyperErlangMomentLoss {k n l : ℕ}
    (d : Fin k → ℕ) (hn : ∑ j, d j = n) (w m : Fin l → ℝ) :
    DifferentiableOn ℝ (fun q : (Fin k → ℝ) × (Fin k → ℝ) ↦
      unconstrainedHyperErlangMomentLoss d hn w m q.1 q.2) (hyperErlangParamDomain k) :=
  (contDiffOn_unconstrainedHyperErlangMomentLoss d hn w m).differentiableOn (by simp)

/-- **Unconstrained vs. Constrained Hyper-Erlang Infimum Equality** (`0 < k`, `∀ idx, 0 ≤ w idx`).
-/
theorem sInf_unconstrainedHyperErlangMomentLoss_eq {k n l : ℕ} (hk : 0 < k)
    (d : Fin k → ℕ) (hn : ∑ j, d j = n) {w : Fin l → ℝ} (m : Fin l → ℝ)
    (hw : ∀ idx, 0 ≤ w idx) :
    sInf ((fun q : (Fin k → ℝ) × (Fin k → ℝ) ↦
        unconstrainedHyperErlangMomentLoss d hn w m q.1 q.2) '' hyperErlangParamDomain k) =
      sInf ((fun r : (Fin k → ℝ) × (Fin k → ℝ) ↦
        momentFitLoss w m (hyperErlangAlpha d hn r.1) (hyperErlangSubgenerator d r.2 hn)) ''
          {r | IsHyperErlangParams r.1 r.2}) := by
  let L : (Fin k → ℝ) × (Fin k → ℝ) → ℝ :=
    fun r ↦ momentFitLoss w m (hyperErlangAlpha d hn r.1) (hyperErlangSubgenerator d r.2 hn)
  rw [show (fun q : (Fin k → ℝ) × (Fin k → ℝ) ↦
      unconstrainedHyperErlangMomentLoss d hn w m q.1 q.2) '' hyperErlangParamDomain k =
      L '' (psiMap '' hyperErlangParamDomain k) by
    rw [← image_comp]; exact image_congr fun _ _ ↦ by simp [L]]
  have hsub : psiMap '' hyperErlangParamDomain k ⊆ {r | IsHyperErlangParams r.1 r.2} :=
    fun _ hr ↦ isHyperErlangParams_of_mem_image_psiMap hk hr
  have hne_unc : (L '' (psiMap '' hyperErlangParamDomain k)).Nonempty :=
    ((hyperErlangParamDomain_nonempty k).image psiMap).image L
  have hbdd_con : BddBelow (L '' {r | IsHyperErlangParams r.1 r.2}) :=
    ⟨0, by rintro _ ⟨r, -, rfl⟩; exact momentFitLoss_nonneg hw _ _⟩
  have hbdd_unc : BddBelow (L '' (psiMap '' hyperErlangParamDomain k)) :=
    hbdd_con.mono (image_mono hsub)
  refine le_antisymm (le_csInf (hne_unc.mono (image_mono hsub)) ?_)
    (csInf_le_csInf hbdd_con hne_unc (image_mono hsub))
  rintro _ ⟨r, hr, rfl⟩
  have hcont : ContinuousAt L r :=
    (contDiffAt_hyperErlangMomentFitLoss d hn w m fun j ↦ (hr.lam_pos j).ne').continuousAt
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hr.mem_closure_image_psiMap
  exact ge_of_tendsto (hcont.tendsto.comp hseq_tend) (Eventually.of_forall fun i ↦
    csInf_le hbdd_unc ⟨seq i, hseq_mem i, rfl⟩)

end UnconstrainedReparametrization

/-! ### 4. Cumani CF3 Inclusion, Distribution Hierarchy, and Strict $p < 1$ Separation -/

section CumaniCF3Inclusion

private def erlangShift (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b ↦ if b.val = a.val + 1 then 1 else 0

private lemma erlangSubgenerator_eq_smul_add_shift (m : ℕ) (rate : ℝ) :
    erlangSubgenerator m rate = (-rate) • 1 + rate • erlangShift m := by
  ext a b; by_cases hab : a = b
  · subst hab; simp [erlangShift]
  · by_cases hsucc : b.val = a.val + 1
    · simp [erlangShift, Matrix.one_apply_ne hab, hsucc,
        erlangSubgenerator_of_val_eq_succ m rate hsucc]
    · simp [erlangShift, Matrix.one_apply_ne hab, hsucc, erlangSubgenerator_of_ne m rate hab hsucc]

private lemma erlangShift_pow_apply (m : ℕ) :
    ∀ (r : ℕ) (a b : Fin m), (erlangShift m ^ r) a b = if b.val = a.val + r then 1 else 0
  | 0, a, b => by
      simp only [pow_zero, Nat.add_zero]
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab, show b.val ≠ a.val from fun hv ↦ hab (Fin.ext hv).symm]
  | r + 1, a, b => by
      rw [pow_succ, Matrix.mul_apply]
      by_cases hb : b.val = a.val + (r + 1)
      · let c₀ : Fin m := ⟨a.val + r, by omega⟩
        rw [Finset.sum_eq_single c₀]
        · rw [erlangShift_pow_apply m r a c₀]; simp [erlangShift, c₀, hb, Nat.add_assoc]
        · intro c _ hc; rw [erlangShift_pow_apply m r a c]
          simp [show c.val ≠ a.val + r from fun hv ↦ hc (Fin.ext hv)]
        · intro hmem; exact absurd (Finset.mem_univ c₀) hmem
      · refine (Finset.sum_eq_zero fun c _ ↦ ?_).trans (ite_eq_right hb).symm
        rw [erlangShift_pow_apply m r a c]
        by_cases h1 : c.val = a.val + r
        · simp [erlangShift, h1, show b.val ≠ a.val + r + 1 by omega]
        · simp [h1]

private lemma erlangShift_pow_self (m : ℕ) : erlangShift m ^ m = 0 := by
  ext a b; rw [erlangShift_pow_apply, Matrix.zero_apply]; exact ite_eq_right (by omega)

private noncomputable def erlangStepMat (m : ℕ) (rate c : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (1 - rate / c) • 1 + (rate / c) • erlangShift m

private lemma smul_erlangStepMat (m : ℕ) (rate : ℝ) {c : ℝ} (hc : c ≠ 0) :
    c • erlangStepMat m rate c = c • 1 + erlangSubgenerator m rate := by
  dsimp [erlangStepMat]
  rw [smul_add, smul_smul, smul_smul, mul_sub, mul_one, mul_div_cancel₀ rate hc,
    erlangSubgenerator_eq_smul_add_shift]
  ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma erlangStepMat_entry_nonneg (m : ℕ) {rate c : ℝ} (hrate : 0 < rate) (hle : rate ≤ c)
    (a b : Fin m) : 0 ≤ erlangStepMat m rate c a b := by
  have hc : 0 < c := hrate.trans_le hle
  change 0 ≤ (1 - rate / c) * (1 : Matrix (Fin m) (Fin m) ℝ) a b +
    (rate / c) * (if b.val = a.val + 1 then (1 : ℝ) else 0)
  have h2 : 0 ≤ (if b.val = a.val + 1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one hc).mpr hle))
    (Matrix.isEntrywiseNonneg_one a b)) (mul_nonneg (div_nonneg hrate.le hc.le) h2)

private lemma sum_erlangStepMat_row_le_one (m : ℕ) {rate c : ℝ} (hrate : 0 < rate) (hle : rate ≤ c)
    (a : Fin m) : ∑ b : Fin m, erlangStepMat m rate c a b ≤ 1 := by
  have hc : 0 < c := hrate.trans_le hle
  have hdiv_nn : 0 ≤ rate / c := div_nonneg hrate.le hc.le
  have hone : ∑ b : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) a b = 1 :=
    (Finset.sum_eq_single a (fun b _ hba ↦ by simp [Matrix.one_apply_ne hba.symm])
      (fun hm ↦ absurd (Finset.mem_univ a) hm)).trans (by simp)
  have hshift : ∑ b : Fin m, erlangShift m a b ≤ 1 := by
    by_cases ha : a.val + 1 < m
    · rw [Finset.sum_eq_single ⟨a.val + 1, ha⟩ (fun b _ hb ↦ by
        dsimp [erlangShift]; exact ite_eq_right fun h ↦ hb (Fin.ext h))
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp [erlangShift]
    · rw [Finset.sum_eq_zero fun b _ ↦ by dsimp [erlangShift]; exact ite_eq_right (by omega)]
      norm_num
  rw [show ∑ b : Fin m, erlangStepMat m rate c a b =
      (1 - rate / c) * (∑ b : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) a b) +
        (rate / c) * (∑ b : Fin m, erlangShift m a b) by
    dsimp [erlangStepMat]; simp [Finset.sum_add_distrib, Finset.mul_sum], hone, mul_one]; nlinarith

private noncomputable def erlangProdStep (m : ℕ) (rate : ℝ) (f : ℕ → ℝ) :
    ℕ → Matrix (Fin m) (Fin m) ℝ
  | 0 => 1
  | r + 1 => erlangProdStep m rate f r * erlangStepMat m rate (f r)

private lemma exists_mul_erlangShift_pow_of_prodStep (m : ℕ) {rate : ℝ} (hrate : rate ≠ 0)
    (f : ℕ → ℝ) : ∀ r : ℕ, ∃ Q : Matrix (Fin m) (Fin m) ℝ, erlangProdStep m rate f r =
      Q * erlangShift m ^ ((Finset.range r).filter (fun i ↦ f i = rate)).card
  | 0 => ⟨1, by simp [erlangProdStep]⟩
  | r + 1 => by
      obtain ⟨Q, hQ⟩ := exists_mul_erlangShift_pow_of_prodStep m hrate f r
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases heq : f r = rate
      · refine ⟨Q, ?_⟩; simp only [heq, ↓reduceIte]
        have hself : erlangStepMat m rate rate = erlangShift m := by
          dsimp [erlangStepMat]; simp [div_self hrate]
        rw [Finset.card_insert_of_notMem (by simp), erlangProdStep, hQ, heq, hself,
          Matrix.mul_assoc, ← pow_succ]
      · refine ⟨Q * erlangStepMat m rate (f r), ?_⟩
        simp only [heq, ↓reduceIte]; rw [erlangProdStep, hQ, Matrix.mul_assoc, Matrix.mul_assoc]
        congr 1
        have hcomm : Commute (erlangStepMat m rate (f r)) (erlangShift m) := by
          change erlangStepMat m rate (f r) * erlangShift m = _; dsimp [erlangStepMat]
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
        exact (hcomm.symm.pow_left _).eq

private lemma erlangProdStep_eq_zero_of_le_card (m : ℕ) {rate : ℝ} (hrate : rate ≠ 0)
    (f : ℕ → ℝ) {r : ℕ} (hcard : m ≤ ((Finset.range r).filter (fun i ↦ f i = rate)).card) :
    erlangProdStep m rate f r = 0 := by
  obtain ⟨Q, hQ⟩ := exists_mul_erlangShift_pow_of_prodStep m hrate f r
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hcard
  rw [hQ, hq, pow_add, erlangShift_pow_self, zero_mul, mul_zero]

private lemma summable_exp_entry {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    Summable (fun p : ℕ ↦ ((p.factorial : ℝ)⁻¹) * (M ^ p) a b) := by
  open scoped Matrix.Norms.L2Operator in
  have hsum_mat : Summable (fun p : ℕ ↦ ((p.factorial : ℝ)⁻¹) • M ^ p) := by
    let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.l2OpNormedAlgebraReal
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℝ) M
  let evalAB : Matrix (Fin d) (Fin d) ℝ →+ ℝ := (Matrix.entryLinearMap ℝ ℝ a b).toAddMonoidHom
  exact ⟨_, by simpa [evalAB, Function.comp_def] using
    hsum_mat.hasSum.map evalAB ((continuous_apply b).comp (continuous_apply a))⟩

private lemma exp_smul_mul_of_intertwine {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin m) (Fin m) ℝ} {K : Matrix (Fin n) (Fin m) ℝ}
    (h : A * K = K * B) (x : ℝ) :
    NormedSpace.exp (x • A) * K = K * NormedSpace.exp (x • B) := by
  have hsmul : (x • A) * K = K * (x • B) := by rw [Matrix.smul_mul, h, Matrix.mul_smul]
  have hpow : ∀ p : ℕ, ((x • A) ^ p) * K = K * ((x • B) ^ p) := fun p ↦ by
    induction p with
    | zero => simp
    | succ p ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, hsmul, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc]
  ext i b; rw [Matrix.mul_apply, Matrix.mul_apply]
  have hLHS : ∑ r : Fin n, NormedSpace.exp (x • A) i r * K r b =
      ∑' p : ℕ, ((p.factorial : ℝ)⁻¹) * ((x • A) ^ p * K) i b := by
    simp_rw [exp_apply_eq_tsum (x • A) i, ← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun r _ ↦ (summable_exp_entry (x • A) i r).mul_right (K r b)]
    congr 1; ext p; simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  have hRHS : ∑ a : Fin m, K i a * NormedSpace.exp (x • B) a b =
      ∑' p : ℕ, ((p.factorial : ℝ)⁻¹) * (K * (x • B) ^ p) i b := by
    simp_rw [exp_apply_eq_tsum (x • B) _ b, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun a _ ↦ (summable_exp_entry (x • B) a b).mul_left (K i a)]
    congr 1; ext p; simp only [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hLHS, hRHS]; congr 1; ext p; rw [hpow p]

/-- **Single-Branch Erlang Realization in a Nonincreasing Serial Chain**: if `μ : Fin n → ℝ` is
positive and antitone and contains `rate > 0` with multiplicity at least `m > 0`, then the Erlang
survival function of `(m, rate)` is a nonnegative antitone linear combination (with initial weight
`1`) of row `0` of `exp (x • serialSubgenerator μ)`. -/
theorem exists_antitone_serial_survival_of_erlang {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {rate : ℝ} (hrate : 0 < rate) {μ : Fin n → ℝ} (hμ_pos : ∀ r, 0 < μ r) (hμ_anti : Antitone μ)
    (hmult : m ≤ (Finset.univ.filter fun r : Fin n ↦ μ r = rate).card) :
    ∃ s : Fin n → ℝ, s ⟨0, hn⟩ = 1 ∧ Antitone s ∧ (∀ r, 0 ≤ s r) ∧
      ∀ x : ℝ, 0 ≤ x → phSurvival (coxianAlpha m) (erlangSubgenerator m rate) x =
        ∑ r : Fin n, s r * NormedSpace.exp (x • serialSubgenerator μ) ⟨0, hn⟩ r := by
  let f : ℕ → ℝ := fun i ↦ if hi : i < n then μ ⟨i, hi⟩ else 0
  let rowK : ℕ → (Fin m → ℝ) := fun r ↦ coxianAlpha m ᵥ* erlangProdStep m rate f r
  have hrow_zero : ∀ {r : ℕ}, r ≤ n → (∀ idx : Fin n, μ idx = rate → idx.val < r) → rowK r = 0 := by
    intro r hr hall
    have hcard : ((Finset.range r).filter (fun i ↦ f i = rate)).card =
        (Finset.univ.filter fun idx : Fin n ↦ μ idx = rate).card :=
      Finset.card_bij
        (fun i hi ↦ ⟨i, (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).trans_le hr⟩)
        (fun i hi ↦ by
          obtain ⟨hir, hfi⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa [f, (Finset.mem_range.mp hir).trans_le hr] using hfi⟩)
        (fun _ _ _ _ heq ↦ congrArg Fin.val heq)
        (fun idx hidx ↦ by
          have hμeq := (Finset.mem_filter.mp hidx).2
          exact ⟨idx.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hall idx hμeq),
            by simpa [f, idx.isLt] using hμeq⟩, Fin.ext rfl⟩)
    simp [rowK, erlangProdStep_eq_zero_of_le_card m hrate.ne' f (hcard ▸ hmult)]
  have hrow_n : rowK n = 0 := hrow_zero le_rfl fun idx _ ↦ idx.isLt
  have hrow_lt_rate : ∀ (r : ℕ) (hr : r < n), μ ⟨r, hr⟩ < rate → rowK r = 0 := fun r hr hlt ↦
    hrow_zero hr.le fun idx hμeq ↦ by
      by_contra! hge; linarith [hμ_anti (Fin.le_def (a := ⟨r, hr⟩) (b := idx) |>.mpr hge)]
  have hrow_succ : ∀ (r : ℕ) (hr : r < n),
      rowK (r + 1) = rowK r ᵥ* erlangStepMat m rate (μ ⟨r, hr⟩) := fun r hr ↦ by
    simp [rowK, erlangProdStep, f, hr, Matrix.vecMul_vecMul]
  have hrow_nn : ∀ r ≤ n, ∀ a : Fin m, 0 ≤ rowK r a := by
    intro r; induction r with
    | zero => intro _ a; simpa [rowK, erlangProdStep] using (isProbVec_coxianAlpha hm).nonneg a
    | succ r ih =>
      intro hr1 a; have hr : r < n := by omega
      rw [hrow_succ r hr]; by_cases hle : rate ≤ μ ⟨r, hr⟩
      · rw [Matrix.vecMul, dotProduct]
        exact Finset.sum_nonneg fun b _ ↦
          mul_nonneg (ih hr.le b) (erlangStepMat_entry_nonneg m hrate hle b a)
      · simp [hrow_lt_rate r hr (not_le.mp hle)]
  let s : Fin n → ℝ := fun r ↦ rowK r.val ⬝ᵥ onesVec m
  have hs0 : s ⟨0, hn⟩ = 1 := by
    simpa [s, rowK, erlangProdStep, dotProduct] using (isProbVec_coxianAlpha hm).sum_eq_one
  have hs_nn : ∀ r : Fin n, 0 ≤ s r := fun r ↦
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (hrow_nn r.val r.isLt.le a) zero_le_one
  have hs_step : ∀ (r : ℕ) (hr1 : r + 1 < n), s ⟨r + 1, hr1⟩ ≤ s ⟨r, by omega⟩ := by
    intro r hr1; have hr : r < n := by omega
    dsimp [s]; rw [hrow_succ r hr]; by_cases hle : rate ≤ μ ⟨r, hr⟩
    · rw [← Matrix.dotProduct_mulVec]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hcol : (erlangStepMat m rate (μ ⟨r, hr⟩) *ᵥ onesVec m) a ≤ 1 := by
        simpa [Matrix.mulVec, dotProduct] using sum_erlangStepMat_row_le_one m hrate hle a
      simpa using mul_le_mul_of_nonneg_left hcol (hrow_nn r hr.le a)
    · simp [hrow_lt_rate r hr (not_le.mp hle)]
  have hs_anti : Antitone s := fun i j hij ↦ by
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
    have haux : ∀ p : ℕ, (hp : i.val + p < n) → s ⟨i.val + p, hp⟩ ≤ s i := by
      intro p; induction p with
      | zero => intro hp; rw [show (⟨i.val + 0, hp⟩ : Fin n) = i from Fin.ext (Nat.add_zero i.val)]
      | succ p ih => intro hp; exact (hs_step (i.val + p) hp).trans (ih (by omega))
    rw [show j = ⟨i.val + q, by omega⟩ from Fin.ext hq]; exact haux q (by omega)
  let K : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun r a ↦ rowK r.val a
  have hint : serialSubgenerator μ * K = K * erlangSubgenerator m rate := by
    ext r b
    have hLHS_eq : (serialSubgenerator μ * K) r b =
        (-μ r) * rowK r.val b + μ r * rowK (r.val + 1) b := by
      rw [Matrix.mul_apply, sum_serialSubgenerator_mul]
      by_cases hr1 : r.val + 1 < n
      · simp [K, hr1]
      · simp only [hr1, ↓reduceDIte, add_zero]; simp [K, show r.val + 1 = n by omega, hrow_n]
    rw [hLHS_eq, show (K * erlangSubgenerator m rate) r b =
      (rowK r.val ᵥ* erlangSubgenerator m rate) b from rfl, hrow_succ r.val r.isLt]
    have hcoord := congrFun
      (congrArg (fun M ↦ rowK r.val ᵥ* M) (smul_erlangStepMat m rate (hμ_pos r).ne')) b
    simp only [Matrix.vecMul_smul, Matrix.vecMul_add, Matrix.vecMul_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hcoord; linarith
  refine ⟨s, hs0, hs_anti, hs_nn, fun x hx ↦ ?_⟩
  have hexp := exp_smul_mul_of_intertwine hint x
  have hrow0 : ∀ b : Fin m,
      (NormedSpace.exp (x • serialSubgenerator μ) * K) ⟨0, hn⟩ b =
        (coxianAlpha m ᵥ* NormedSpace.exp (x • erlangSubgenerator m rate)) b := fun b ↦ by
    rw [hexp, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [K, rowK, erlangProdStep]
  rw [phSurvival_of_nonneg _ _ hx, dotProduct]
  calc ∑ b : Fin m, (coxianAlpha m ᵥ* NormedSpace.exp (x • erlangSubgenerator m rate)) b *
        onesVec m b
      = ∑ b : Fin m, ∑ r : Fin n,
          NormedSpace.exp (x • serialSubgenerator μ) ⟨0, hn⟩ r * rowK r.val b :=
        Finset.sum_congr rfl fun b _ ↦ by
          rw [onesVec_apply, mul_one, ← hrow0 b, Matrix.mul_apply]; rfl
    _ = ∑ r : Fin n, s r * NormedSpace.exp (x • serialSubgenerator μ) ⟨0, hn⟩ r := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.mul_sum, mul_comm]; congr 1; simp [s, dotProduct]

/-- **Cumani CF3 Realization Theorem ($\mathrm{Hyper\text{-}Erlang}(n) \subseteq
\mathrm{Coxian}_{[0,1]}(n)$)**: every Markovian Hyper-Erlang representation of total order `n` is
realized by an extended Coxian representation `(coxianAlpha n, coxianSubgenerator μ p)` of order
`n` (`IsExtendedCoxianParams μ p`) with identical survival function, CDF, probability measure
`phMeasure`, and raw moments of all orders. -/
theorem IsHyperErlangParams.exists_extendedCoxianParams {k n : ℕ} {d : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) (hn : ∑ j, d j = n) {ω lam : Fin k → ℝ} (h : IsHyperErlangParams ω lam) :
    ∃ (μ : Fin n → ℝ) (p : Fin (n - 1) → ℝ),
      IsExtendedCoxianParams μ p ∧
      phSurvival (coxianAlpha n) (coxianSubgenerator μ p) =
        phSurvival (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn) ∧
      phCDF (coxianAlpha n) (coxianSubgenerator μ p) =
        phCDF (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn) ∧
      phMeasure (coxianAlpha n) (coxianSubgenerator μ p) =
        phMeasure (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn) ∧
      ∀ i : ℕ, coxianMoment μ p i = hyperErlangMoment d hn ω lam i := by
  have hk : 0 < k := h.pos_k
  have hn_pos : 0 < n := lt_of_lt_of_le (hd ⟨0, hk⟩)
    (hn ▸ Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j)) (Finset.mem_univ (⟨0, hk⟩ : Fin k)))
  let e := hyperErlangEquiv d hn
  let rawRate : Fin n → ℝ := fun idx ↦ lam (e.symm idx).1
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc rawRate
  let μ : Fin n → ℝ := rawRate ∘ σ
  have hμ_anti : Antitone μ := Tuple.antitone_sortDesc rawRate
  have hμ_pos : ∀ r : Fin n, 0 < μ r := fun r ↦ h.lam_pos (e.symm (σ r)).1
  have hmult : ∀ j : Fin k, d j ≤ (Finset.univ.filter fun r : Fin n ↦ μ r = lam j).card := by
    intro j
    have hperm : (Finset.univ.filter fun r : Fin n ↦ μ r = lam j).card =
        (Finset.univ.filter fun idx : Fin n ↦ rawRate idx = lam j).card :=
      Finset.card_bij (fun r _ ↦ σ r)
        (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ _ _ heq ↦ σ.injective heq)
        (fun idx hidx ↦ ⟨σ.symm idx, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa [μ] using (Finset.mem_filter.mp hidx).2⟩,
          σ.apply_symm_apply idx⟩)
    rw [hperm]
    let emb : Fin (d j) → Fin n := fun a ↦ e ⟨j, a⟩
    have hinj : Function.Injective emb :=
      fun a₁ a₂ heq ↦ eq_of_heq (Sigma.ext_iff.mp (e.injective heq)).2
    have hsub : Finset.univ.image emb ⊆ Finset.univ.filter (fun idx ↦ rawRate idx = lam j) := by
      intro idx hidx; obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hidx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [rawRate, emb]⟩
    simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card hsub
  choose sBranch hs0 hs_anti hs_nn hs_surv using fun j : Fin k ↦
    exists_antitone_serial_survival_of_erlang (hd j) hn_pos (h.lam_pos j) hμ_pos hμ_anti (hmult j)
  let sTotal : Fin n → ℝ := fun r ↦ ∑ j : Fin k, ω j * sBranch j r
  have hsTotal0 : sTotal ⟨0, hn_pos⟩ = 1 := by
    dsimp [sTotal]; simp_rw [hs0, mul_one]; exact h.isProbVec.sum_eq_one
  have hsTotal_anti : Antitone sTotal := fun r₁ r₂ hr ↦
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hs_anti j hr) (h.isProbVec.nonneg j)
  have hsTotal_nn : ∀ r : Fin n, 0 ≤ sTotal r := fun r ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (h.isProbVec.nonneg j) (hs_nn j r)
  obtain ⟨p, hp, hprod⟩ :=
    exists_extendedCoxianParams_of_antitone_survival hn_pos hμ_pos hsTotal0 hsTotal_anti hsTotal_nn
  have hsurv_eq : phSurvival (coxianAlpha n) (coxianSubgenerator μ p) =
      phSurvival (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn) := by
    ext x; by_cases hx : 0 ≤ x
    · rw [phSurvival_coxian_eq_sum_serial hn_pos μ p hx,
        phSurvival_hyperErlang_of_nonneg d hn ω lam hx]
      simp_rw [hprod, sTotal, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [hs_surv j x hx, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    · rw [phSurvival_of_neg _ _ (not_le.mp hx), phSurvival_of_neg _ _ (not_le.mp hx)]
  have hcdf_eq : phCDF (coxianAlpha n) (coxianSubgenerator μ p) =
      phCDF (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn) := funext fun x ↦ by
    linarith [phCDF_add_phSurvival (coxianAlpha n) (coxianSubgenerator μ p) x,
      phCDF_add_phSurvival (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn) x,
      congrFun hsurv_eq x]
  have hCoxPH := hp.isMarkovianPH_coxian hn_pos
  have hHEPH := h.isMarkovianPH hd hn
  have hmeas_eq : phMeasure (coxianAlpha n) (coxianSubgenerator μ p) =
      phMeasure (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn) := by
    let _ := hCoxPH.isProbabilityMeasure_phMeasure
    let _ := hHEPH.isProbabilityMeasure_phMeasure
    refine Measure.eq_of_cdf _ _ ?_; ext x
    rw [hCoxPH.cdf_phMeasure_eq x, hHEPH.cdf_phMeasure_eq x, hcdf_eq]
  refine ⟨μ, p, hp, hsurv_eq, hcdf_eq, hmeas_eq, fun i ↦ ?_⟩
  rw [coxianMoment_def, hyperErlangMoment_def, ← hCoxPH.integral_pow_phMeasure i,
    ← hHEPH.integral_pow_phMeasure i, hmeas_eq]

/-- Set of probability measures on `ℝ` realizable by an order-`n` general Markovian PH. -/
def generalPHLaws (n : ℕ) : Set (Measure ℝ) :=
  {ν | ∃ (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ), IsMarkovianPH α T ∧ phMeasure α T = ν}
/-- Set of probability measures on `ℝ` realizable by an order-`n` extended ($[0, 1]$) Coxian PH. -/
def extendedCoxianPHLaws (n : ℕ) : Set (Measure ℝ) :=
  {ν | ∃ (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ),
    IsExtendedCoxianParams lam p ∧ phMeasure (coxianAlpha n) (coxianSubgenerator lam p) = ν}
/-- Set of probability measures on `ℝ` realizable by an order-`n` strict ($[0, 1)$) Coxian PH. -/
def validCoxianPHLaws (n : ℕ) : Set (Measure ℝ) :=
  {ν | ∃ (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ),
    IsValidCoxianParams lam p ∧ phMeasure (coxianAlpha n) (coxianSubgenerator lam p) = ν}
/-- Set of probability measures on `ℝ` realizable by an order-`n` Markovian Hyper-Erlang PH. -/
def hyperErlangPHLaws (n : ℕ) : Set (Measure ℝ) :=
  {ν | ∃ (k : ℕ) (d : Fin k → ℕ) (hn : ∑ j, d j = n) (ω lam : Fin k → ℝ),
    (∀ j, 0 < d j) ∧ IsHyperErlangParams ω lam ∧
      phMeasure (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn) = ν}

/-- Law-level inclusion `hyperErlangPHLaws n ⊆ extendedCoxianPHLaws n` for every `n : ℕ`. -/
theorem hyperErlangPHLaws_subset_extendedCoxianPHLaws (n : ℕ) :
    hyperErlangPHLaws n ⊆ extendedCoxianPHLaws n := by
  rintro _ ⟨k, d, hn, ω, lam, hd, hparams, rfl⟩
  obtain ⟨μ, p, hp, -, -, hmeas, -⟩ := hparams.exists_extendedCoxianParams hd hn
  exact ⟨μ, p, hp, hmeas⟩

/-- Law-level inclusion `validCoxianPHLaws n ⊆ extendedCoxianPHLaws n` for every `n : ℕ`. -/
theorem validCoxianPHLaws_subset_extendedCoxianPHLaws (n : ℕ) :
    validCoxianPHLaws n ⊆ extendedCoxianPHLaws n := by
  rintro _ ⟨lam, p, h, rfl⟩; exact ⟨lam, p, h.isExtendedCoxianParams, rfl⟩

/-- Law-level inclusion `extendedCoxianPHLaws n ⊆ generalPHLaws n` for every `0 < n`. -/
theorem extendedCoxianPHLaws_subset_generalPHLaws {n : ℕ} (hn : 0 < n) :
    extendedCoxianPHLaws n ⊆ generalPHLaws n := by
  rintro _ ⟨lam, p, h, rfl⟩
  exact ⟨coxianAlpha n, coxianSubgenerator lam p, h.isMarkovianPH_coxian hn, rfl⟩

/-- **Pointwise Density Uniqueness of Markovian PH Laws**: equal `phMeasure`s imply equal
`phDensity`s everywhere on `ℝ`. -/
theorem IsMarkovianPH.phDensity_eq_of_phMeasure_eq {n₁ n₂ : ℕ} {α₁ : Fin n₁ → ℝ}
    {T₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {α₂ : Fin n₂ → ℝ} {T₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (h₁ : IsMarkovianPH α₁ T₁) (h₂ : IsMarkovianPH α₂ T₂)
    (hmeas : phMeasure α₁ T₁ = phMeasure α₂ T₂) : phDensity α₁ T₁ = phDensity α₂ T₂ := by
  have hsurv : phSurvival α₁ T₁ = phSurvival α₂ T₂ := funext fun x ↦ by
    have hcdf : phCDF α₁ T₁ x = phCDF α₂ T₂ x := by
      rw [← h₁.cdf_phMeasure_eq x, ← h₂.cdf_phMeasure_eq x, hmeas]
    linarith [phCDF_add_phSurvival α₁ T₁ x, phCDF_add_phSurvival α₂ T₂ x]
  have hderiv : ∀ {n : ℕ} (α : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) {x : ℝ},
      0 < x → HasDerivAt (phSurvival α T) (-phDensity α T x) x := by
    intro n α T x hx; rw [phDensity_of_pos α T hx]
    refine (hasDerivAt_phSurvival_core α T x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with u hu; exact phSurvival_of_nonneg α T (le_of_lt hu)
  ext x; by_cases hx : 0 < x
  · have hd₁ := hderiv α₁ T₁ hx; rw [hsurv] at hd₁; linarith [hd₁.unique (hderiv α₂ T₂ hx)]
  · rw [phDensity_of_nonpos α₁ T₁ (not_lt.mp hx), phDensity_of_nonpos α₂ T₂ (not_lt.mp hx)]

/-- Exact right-hand limit of a Hyper-Erlang density at `0⁺`: `∑ j with d j = 1, ω j * lam j`. -/
theorem tendsto_phDensity_hyperErlang_nhdsWithin_zero {k n : ℕ} {d : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) (hn : ∑ j, d j = n) (ω lam : Fin k → ℝ) :
    Tendsto (phDensity (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∑ j : Fin k, if d j = 1 then ω j * lam j else 0)) := by
  rw [funext (phDensity_hyperErlang d hn ω lam)]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  by_cases h1 : d j = 1
  · simp only [h1, ↓reduceIte]
    have hlim : Tendsto (phDensity (coxianAlpha (d j)) (erlangSubgenerator (d j) (lam j)))
        (nhdsWithin 0 (Ioi 0)) (𝓝 (lam j)) := by
      revert h1; generalize d j = m; rintro rfl
      have ht := tendsto_phDensity_coxian_nhdsWithin_zero Nat.one_pos
        (fun _ : Fin 1 ↦ lam j) (fun _ : Fin 0 ↦ (1 : ℝ))
      rwa [phExitRates_coxianSubgenerator_last _ _ ⟨0, Nat.one_pos⟩ rfl] at ht
    exact hlim.const_mul (ω j)
  · simp only [h1, ↓reduceIte]
    simpa using (tendsto_phDensity_erlang_nhdsWithin_zero_of_two_le
      (by have := hd j; omega) (lam j)).const_mul (ω j)

/-- Whenever `∀ j, 2 ≤ d j`, the Hyper-Erlang density tends to `0` as `x → 0⁺`. -/
theorem tendsto_phDensity_hyperErlang_nhdsWithin_zero_of_two_le {k n : ℕ} {d : Fin k → ℕ}
    (hd : ∀ j, 2 ≤ d j) (hn : ∑ j, d j = n) (ω lam : Fin k → ℝ) :
    Tendsto (phDensity (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have h0 : (∑ j : Fin k, if d j = 1 then ω j * lam j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by have := hd j; omega)
  simpa [h0] using
    tendsto_phDensity_hyperErlang_nhdsWithin_zero (fun j ↦ by have := hd j; omega) hn ω lam

/-- **General Strict-$p < 1$ Coxian Separation Theorem**: any Markovian Hyper-Erlang distribution
with `∀ j, 2 ≤ d j` has `0⁺` density limit `0`, so its law `phMeasure` is unequal to every strict
Coxian representation (`IsValidCoxianParams`, $0 \le p_i < 1$) of any positive order `m ≥ 1`. -/
theorem phMeasure_coxian_ne_hyperErlang_of_two_le {k n m : ℕ} (hm : 1 ≤ m)
    {d : Fin k → ℕ} (hd : ∀ j, 2 ≤ d j) (hn : ∑ j, d j = n) {ω lam : Fin k → ℝ}
    (hHE : IsHyperErlangParams ω lam) {μ : Fin m → ℝ} {p : Fin (m - 1) → ℝ}
    (hCox : IsValidCoxianParams μ p) :
    phMeasure (coxianAlpha m) (coxianSubgenerator μ p) ≠
      phMeasure (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn) := by
  intro hmeas
  have hdens := (hCox.isMarkovianPH_coxian (by omega)).phDensity_eq_of_phMeasure_eq
    (hHE.isMarkovianPH (fun j ↦ by have := hd j; omega) hn) hmeas
  have hlim_zero : Tendsto (phDensity (coxianAlpha m) (coxianSubgenerator μ p))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
    hdens ▸ tendsto_phDensity_hyperErlang_nhdsWithin_zero_of_two_le hd hn ω lam
  have _ : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by simp [closure_Ioi])
  by_cases hm2 : 2 ≤ m
  · obtain ⟨hlim_pos, hpos⟩ := hCox.tendsto_phDensity_coxian_of_two_le hm2
    linarith [tendsto_nhds_unique hlim_zero hlim_pos]
  · have hm1 : m = 1 := by omega
    subst hm1
    obtain ⟨hlim_pos, hpos⟩ := tendsto_phDensity_coxian_fin_one_nhdsWithin_zero (hCox.1 0) p
    linarith [tendsto_nhds_unique hlim_zero hlim_pos]

/-- Concrete 4-phase Hyper-Erlang block sizes `![2, 2]` (`n = 4, k = 2`). -/
def hyperErlangStrictCoxianSepBlocks : Fin 2 → ℕ := ![2, 2]
/-- Strictly interior mixture weights `![1 / 2, 1 / 2]` for the 4-phase separation witness. -/
noncomputable def hyperErlangStrictCoxianSepOmega : Fin 2 → ℝ := ![1 / 2, 1 / 2]
/-- Positive branch rates `![1, 1]` for the 4-phase separation witness. -/
def hyperErlangStrictCoxianSepLam : Fin 2 → ℝ := ![1, 1]
/-- Block sizes `hyperErlangStrictCoxianSepBlocks` sum to `4`. -/
@[grind =] theorem sum_hyperErlangStrictCoxianSepBlocks :
    ∑ j, hyperErlangStrictCoxianSepBlocks j = 4 := by decide

/-- `(![1 / 2, 1 / 2], ![1, 1])` satisfies `IsInteriorHyperErlangParams`. -/
theorem isInteriorHyperErlangParams_hyperErlangStrictCoxianSep :
    IsInteriorHyperErlangParams hyperErlangStrictCoxianSepOmega hyperErlangStrictCoxianSepLam := by
  rw [isInteriorHyperErlangParams_iff]
  refine ⟨fun j ↦ by fin_cases j <;> norm_num [hyperErlangStrictCoxianSepOmega], ?_,
    fun j ↦ by fin_cases j <;> norm_num [hyperErlangStrictCoxianSepLam]⟩
  simp [Fin.sum_univ_two, hyperErlangStrictCoxianSepOmega]; norm_num

/-- **Concrete 4-Phase Strict-$p < 1$ Separation**: for every `m ≥ 1` and `IsValidCoxianParams μ p`
on `Fin m`, `phMeasure (coxianAlpha m) (coxianSubgenerator μ p)` is unequal to the 4-phase
Hyper-Erlang witness `d = ![2, 2]`, `ω = ![1 / 2, 1 / 2]`, `lam = ![1, 1]`. -/
theorem phMeasure_coxian_ne_hyperErlangStrictCoxianSep {m : ℕ} (hm : 1 ≤ m)
    {μ : Fin m → ℝ} {p : Fin (m - 1) → ℝ} (hCox : IsValidCoxianParams μ p) :
    phMeasure (coxianAlpha m) (coxianSubgenerator μ p) ≠
      phMeasure
        (hyperErlangAlpha hyperErlangStrictCoxianSepBlocks sum_hyperErlangStrictCoxianSepBlocks
          hyperErlangStrictCoxianSepOmega)
        (hyperErlangSubgenerator hyperErlangStrictCoxianSepBlocks hyperErlangStrictCoxianSepLam
          sum_hyperErlangStrictCoxianSepBlocks) :=
  phMeasure_coxian_ne_hyperErlang_of_two_le hm (by decide) sum_hyperErlangStrictCoxianSepBlocks
    isInteriorHyperErlangParams_hyperErlangStrictCoxianSep.isHyperErlangParams hCox

/-- `hyperErlangPHLaws 4` is not contained in `validCoxianPHLaws 4`. -/
theorem not_hyperErlangPHLaws_subset_validCoxianPHLaws_fin_four :
    ¬ (hyperErlangPHLaws 4 ⊆ validCoxianPHLaws 4) := by
  intro hsub
  obtain ⟨μ, p, hCox, hmeas⟩ := hsub ⟨2, hyperErlangStrictCoxianSepBlocks,
    sum_hyperErlangStrictCoxianSepBlocks, hyperErlangStrictCoxianSepOmega,
    hyperErlangStrictCoxianSepLam, by decide,
    isInteriorHyperErlangParams_hyperErlangStrictCoxianSep.isHyperErlangParams, rfl⟩
  exact phMeasure_coxian_ne_hyperErlangStrictCoxianSep (by decide) hCox hmeas

/-- **Strict Inclusion `hyperErlangPHLaws 2 ⊂ extendedCoxianPHLaws 2`**. -/
theorem hyperErlangPHLaws_ssubset_extendedCoxianPHLaws_fin_two :
    hyperErlangPHLaws 2 ⊂ extendedCoxianPHLaws 2 := by
  refine ssubset_iff_subset_not_subset.mpr
    ⟨hyperErlangPHLaws_subset_extendedCoxianPHLaws 2, fun hsub ↦ ?_⟩
  let μ : Fin 2 → ℝ := ![1, 2]; let p : Fin 1 → ℝ := ![1]
  have hp_ext : IsExtendedCoxianParams μ p :=
    ⟨fun j ↦ by fin_cases j <;> norm_num [μ], fun j ↦ by fin_cases j; norm_num [p]⟩
  obtain ⟨k, d, hn, ω, lam, hd, hHE, hmeas⟩ := hsub ⟨μ, p, hp_ext, rfl⟩
  have hCoxPH := hp_ext.isMarkovianPH_coxian (by decide); have hHEPH := hHE.isMarkovianPH hd hn
  have _ : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by simp [closure_Ioi])
  have hlim_cox : Tendsto (phDensity (coxianAlpha 2) (coxianSubgenerator μ p))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    simpa [μ, p] using tendsto_phDensity_coxian_nhdsWithin_zero_of_two_le (by decide) μ p
  have hlim_he := tendsto_phDensity_hyperErlang_nhdsWithin_zero hd hn ω lam
  rw [hHEPH.phDensity_eq_of_phMeasure_eq hCoxPH hmeas] at hlim_he
  have hsum0 := tendsto_nhds_unique hlim_he hlim_cox
  obtain ⟨j₀, hj₀_pos⟩ := hHE.isProbVec.exists_pos
  have hdj₀_ne_one : d j₀ ≠ 1 := fun h1 ↦ by
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        0 ≤ (if d i = 1 then ω i * lam i else 0) := fun i _ ↦ by
      split_ifs
      · exact mul_nonneg (hHE.isProbVec.nonneg i) (hHE.lam_pos i).le
      · exact le_rfl
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 j₀ (Finset.mem_univ j₀)
    simp only [h1, ↓reduceIte] at h0
    exact hj₀_pos.ne' ((mul_eq_zero.mp h0).resolve_right (hHE.lam_pos j₀).ne')
  have hdj₀ : d j₀ = 2 := by
    have := hn ▸ Finset.single_le_sum (fun i _ ↦ Nat.zero_le (d i)) (Finset.mem_univ j₀)
    have := hd j₀; omega
  have huniq : ∀ j : Fin k, j = j₀ := fun j ↦ by
    by_contra hne
    have := Finset.add_sum_erase Finset.univ d (Finset.mem_univ j₀)
    have := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (d i))
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
    have := hd j; omega
  have hω_j₀ : ω j₀ = 1 := by
    have hs := hHE.isProbVec.sum_eq_one
    rwa [Finset.sum_eq_single j₀ (fun j _ hj ↦ absurd (huniq j) hj)
      (fun hm ↦ absurd (Finset.mem_univ j₀) hm)] at hs
  have hm_eq : ∀ i : ℕ, phMatrixMoment (hyperErlangAlpha d hn ω)
      (hyperErlangSubgenerator d lam hn) i =
      phMatrixMoment (coxianAlpha 2) (coxianSubgenerator μ p) i := fun i ↦ by
    rw [← hHEPH.integral_pow_phMeasure i, ← hCoxPH.integral_pow_phMeasure i, hmeas]
  have hm1_he : phMatrixMoment (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn) 1 =
      2 * (lam j₀)⁻¹ := by
    rw [phMatrixMoment_hyperErlang hd hn ω hHE.lam_pos 1,
      Finset.sum_eq_single j₀ (fun j _ hj ↦ absurd (huniq j) hj)
        (fun hm ↦ absurd (Finset.mem_univ j₀) hm), hω_j₀, hdj₀]; norm_num
  have hm2_he : phMatrixMoment (hyperErlangAlpha d hn ω) (hyperErlangSubgenerator d lam hn) 2 =
      6 * (lam j₀)⁻¹ ^ 2 := by
    rw [phMatrixMoment_hyperErlang hd hn ω hHE.lam_pos 2,
      Finset.sum_eq_single j₀ (fun j _ hj ↦ absurd (huniq j) hj)
        (fun hm ↦ absurd (Finset.mem_univ j₀) hm), hω_j₀, hdj₀]; norm_num; ring
  have hinv_mat : (-coxianSubgenerator μ p)⁻¹ = Matrix.of ![![1, (1 / 2 : ℝ)], ![0, 1 / 2]] := by
    refine Matrix.inv_eq_right_inv ?_; ext a b; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp [μ, p, coxianSubgenerator_apply]
  have hm1_cox : phMatrixMoment (coxianAlpha 2) (coxianSubgenerator μ p) 1 = 3 / 2 := by
    rw [phMatrixMoment_eq_neg_inv_pow, pow_one, hinv_mat]
    simp [dotProduct, Matrix.vecMul, Fin.sum_univ_two]; norm_num
  have hm2_cox : phMatrixMoment (coxianAlpha 2) (coxianSubgenerator μ p) 2 = 7 / 2 := by
    rw [phMatrixMoment_eq_neg_inv_pow, sq, hinv_mat]
    simp [dotProduct, Matrix.vecMul, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hx : (lam j₀)⁻¹ = 3 / 4 := by linarith [hm1_he.symm.trans ((hm_eq 1).trans hm1_cox)]
  have heq2 : 6 * (lam j₀)⁻¹ ^ 2 = 7 / 2 := hm2_he.symm.trans ((hm_eq 2).trans hm2_cox)
  rw [hx] at heq2; norm_num at heq2

end CumaniCF3Inclusion

/-! ### 5. Experimental Hyper-Erlang Block-Size Configurations -/

section ExperimentalBlockConfigs

/-- Hyper-Erlang block-size configuration $\{3, 4, 6, 7\}$ for total order $n = 20$ ($k = 4$). -/
def hyperErlangBlocks20 : Fin 4 → ℕ := ![3, 4, 6, 7]
/-- Hyper-Erlang block sizes $\{3, 4, 6, 7, 8, 10, 12\}$ for order $n = 50$ ($k = 7$). -/
def hyperErlangBlocks50 : Fin 7 → ℕ := ![3, 4, 6, 7, 8, 10, 12]
/-- Block sizes $\{3, 4, 6, 7, 8, 10, 10, 10, 10, 12, 20\}$ for order $n = 100$ ($k = 11$). -/
def hyperErlangBlocks100 : Fin 11 → ℕ := ![3, 4, 6, 7, 8, 10, 10, 10, 10, 12, 20]

@[simp, grind =] theorem sum_hyperErlangBlocks20 : ∑ j, hyperErlangBlocks20 j = 20 := by decide
@[simp, grind =] theorem sum_hyperErlangBlocks50 : ∑ j, hyperErlangBlocks50 j = 50 := by decide
@[simp, grind =] theorem sum_hyperErlangBlocks100 : ∑ j, hyperErlangBlocks100 j = 100 := by decide
/-- Every block in `hyperErlangBlocks20` has size at least `3`. -/
theorem three_le_hyperErlangBlocks20 : ∀ j, 3 ≤ hyperErlangBlocks20 j := by decide
/-- Every block in `hyperErlangBlocks20` has positive size. -/
theorem hyperErlangBlocks20_pos : ∀ j, 0 < hyperErlangBlocks20 j := by decide
/-- Every block in `hyperErlangBlocks50` has size at least `3`. -/
theorem three_le_hyperErlangBlocks50 : ∀ j, 3 ≤ hyperErlangBlocks50 j := by decide
/-- Every block in `hyperErlangBlocks50` has positive size. -/
theorem hyperErlangBlocks50_pos : ∀ j, 0 < hyperErlangBlocks50 j := by decide
/-- Every block in `hyperErlangBlocks100` has size at least `3`. -/
theorem three_le_hyperErlangBlocks100 : ∀ j, 3 ≤ hyperErlangBlocks100 j := by decide
/-- Every block in `hyperErlangBlocks100` has positive size. -/
theorem hyperErlangBlocks100_pos : ∀ j, 0 < hyperErlangBlocks100 j := by decide

end ExperimentalBlockConfigs

end Papers.arxiv_2505_20379
