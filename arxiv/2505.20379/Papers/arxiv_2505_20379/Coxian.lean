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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2505_20379.PhaseTypeTransformations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Coxian Phase-Type Representations, Serial Intertwining, and Unconstrained Re-parametrization

This module formalizes the Markovian Coxian (acyclic CF3) phase-type family, its absorption rates
and initial density behavior, the exact algebraic intertwining between general Coxian chains and
pure serial bidiagonal chains, the unconstrained sigmoid/square re-parametrization $\phi$, the
exact interior image characterization, its boundary counterexample and closure density, and the
smoothness and infimum equivalence of the unconstrained Coxian moment-fitting objective under
standard Lean axioms.

## Main declarations

- **Coxian parameter predicates and Markovian representation**:
  `IsValidCoxianParams`, `IsInteriorCoxianParams`, `IsExtendedCoxianParams`, `coxianAlpha`,
  `coxianSubgenerator` (`isUpperTriangular_coxianSubgenerator`, `det_coxianSubgenerator`),
  `phExitRates_coxianSubgenerator_of_lt`, `phExitRates_coxianSubgenerator_last`,
  `tendsto_phDensity_coxian_nhdsWithin_zero`,
  `IsValidCoxianParams.tendsto_phDensity_coxian_of_two_le`,
  `tendsto_phDensity_coxian_fin_one_nhdsWithin_zero`,
  `IsExtendedCoxianParams.isSubgenerator_coxianSubgenerator`,
  `IsExtendedCoxianParams.isMarkovianPH_coxian`, `IsValidCoxianParams.isMarkovianPH_coxian`,
  `coxianMoment`.
- **Serial chain and survival-product intertwining API**:
  `serialSubgenerator`, `coxianSurvivalProd`, `diagonal_coxianSurvivalProd_mul_coxianSubgenerator`,
  `diagonal_coxianSurvivalProd_mul_exp_coxianSubgenerator`, `exp_coxianSubgenerator_zero_apply`,
  `phSurvival_coxian_eq_sum_serial`, `exists_extendedCoxianParams_of_antitone_survival`.
- **Unconstrained re-parametrization $\phi$, exact image, counterexample, and loss equivalence**:
  `coxianParamDomain`, `isOpen_coxianParamDomain`, `phiLambda`, `phiP`, `phiMap`, `phiRightInv`,
  `IsInteriorCoxianParams.phiRightInv_mem_coxianParamDomain`,
  `IsInteriorCoxianParams.phiMap_phiRightInv`, `image_phiMap_coxianParamDomain`,
  `isValidCoxianParams_of_mem_image_phiMap`, `coxianZeroPCounterexampleLam`,
  `coxianZeroPCounterexampleP`, `isMarkovianPH_coxianZeroPCounterexample`,
  `coxianZeroPCounterexample_notMem_image_phiMap`,
  `IsExtendedCoxianParams.mem_closure_image_phiMap`, `unconstrainedCoxianMomentLoss`,
  `contDiffOn_unconstrainedCoxianMomentLoss`, `differentiableOn_unconstrainedCoxianMomentLoss`,
  `sInf_unconstrainedCoxianMomentLoss_eq_valid`, `sInf_unconstrainedCoxianMomentLoss_eq_extended`.

## Source correspondence

- `arxiv.tex`, Section 4.2 (`\label{sec:cox_representation}`,
  lines 436–539):
  - Coxian parameter vectors (`\label{eq:parametrization-Coxian}`), raw moments
    (`\label{eq:momcoxian}`), Markovian pair $(\bm{\alpha}, \bm{T})$ (`\label{eq:CoxianPH}`), and
    absorption transitions in Figure 1 (`\label{fig:coxian}`).
  - Extended continuation probabilities $p_j \in [0, 1]$ matching Cumani's CF3 canonical form
    (Figure 1) and uniform $[0, 1]$ sampling in Section 6.1.1 (`\label{sec:sampling}`, line 751).
  - Unconstrained parameter space $(\mathbb{R} \setminus \{0\})^n \times \mathbb{R}^{n-1}$
    (`\label{eq:re-parametrization-Coxian}`), re-parametrization map $\phi$
    (`\label{eq:parametrization-map-Coxian}`), Proposition 2 (lines 523–531), and unconstrained
    moment-fitting objective (`\label{eq:opt-unconstrained-Coxian}`).
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology ContDiff

namespace Papers.arxiv_2505_20379

/-! ### 1. Coxian Parameter Predicates, Markovian Representation, and Absorption Rates -/

section CoxianRepresentation

/-- A pair `(lam, p)` is a **valid Coxian parameter pair** of order `n` if every phase intensity
`lam j` is strictly positive and every continuation probability `p j` lies in `[0, 1)`. -/
def IsValidCoxianParams {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) : Prop :=
  (∀ j, 0 < lam j) ∧ (∀ j, 0 ≤ p j ∧ p j < 1)

theorem isValidCoxianParams_def {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) :
    IsValidCoxianParams lam p ↔ (∀ j, 0 < lam j) ∧ (∀ j, 0 ≤ p j ∧ p j < 1) := Iff.rfl

@[simp, grind =]
theorem isValidCoxianParams_iff {n : ℕ} {lam : Fin n → ℝ} {p : Fin (n - 1) → ℝ} :
    IsValidCoxianParams lam p ↔ (∀ j, 0 < lam j) ∧ (∀ j, 0 ≤ p j ∧ p j < 1) := Iff.rfl

/-- A pair `(lam, p)` is a **strictly interior Coxian parameter pair** of order `n` if every phase
intensity `lam j` is strictly positive and every continuation probability `p j` lies in `(0, 1)`. -/
def IsInteriorCoxianParams {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) : Prop :=
  (∀ j, 0 < lam j) ∧ (∀ j, 0 < p j ∧ p j < 1)

theorem isInteriorCoxianParams_def {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) :
    IsInteriorCoxianParams lam p ↔ (∀ j, 0 < lam j) ∧ (∀ j, 0 < p j ∧ p j < 1) := Iff.rfl

@[simp, grind =]
theorem isInteriorCoxianParams_iff {n : ℕ} {lam : Fin n → ℝ} {p : Fin (n - 1) → ℝ} :
    IsInteriorCoxianParams lam p ↔ (∀ j, 0 < lam j) ∧ (∀ j, 0 < p j ∧ p j < 1) := Iff.rfl

/-- Every strictly interior Coxian parameter pair is a valid Coxian parameter pair. -/
theorem IsInteriorCoxianParams.isValidCoxianParams {n : ℕ} {lam : Fin n → ℝ} {p : Fin (n - 1) → ℝ}
    (h : IsInteriorCoxianParams lam p) : IsValidCoxianParams lam p :=
  ⟨h.1, fun j ↦ ⟨(h.2 j).1.le, (h.2 j).2⟩⟩

/-- A pair `(lam, p)` is an **extended Coxian parameter pair** of order `n` (allowing pure serial
transitions $p_j = 1$) if every phase intensity `lam j` is strictly positive and every continuation
probability `p j` lies in `[0, 1]`. -/
def IsExtendedCoxianParams {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) : Prop :=
  (∀ j, 0 < lam j) ∧ (∀ j, 0 ≤ p j ∧ p j ≤ 1)

theorem isExtendedCoxianParams_def {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) :
    IsExtendedCoxianParams lam p ↔ (∀ j, 0 < lam j) ∧ (∀ j, 0 ≤ p j ∧ p j ≤ 1) := Iff.rfl

@[simp, grind =]
theorem isExtendedCoxianParams_iff {n : ℕ} {lam : Fin n → ℝ} {p : Fin (n - 1) → ℝ} :
    IsExtendedCoxianParams lam p ↔ (∀ j, 0 < lam j) ∧ (∀ j, 0 ≤ p j ∧ p j ≤ 1) := Iff.rfl

/-- Every valid Coxian parameter pair is an extended Coxian parameter pair. -/
theorem IsValidCoxianParams.isExtendedCoxianParams {n : ℕ} {lam : Fin n → ℝ} {p : Fin (n - 1) → ℝ}
    (h : IsValidCoxianParams lam p) : IsExtendedCoxianParams lam p :=
  ⟨h.1, fun j ↦ ⟨(h.2 j).1, (h.2 j).2.le⟩⟩

/-- The **Coxian initial probability vector** $[1, 0, \dots, 0]$ on `Fin n`, starting almost surely
in phase `0`. -/
def coxianAlpha (n : ℕ) : Fin n → ℝ := fun i ↦ if i.val = 0 then 1 else 0

theorem coxianAlpha_def (n : ℕ) :
    coxianAlpha n = fun i : Fin n ↦ if i.val = 0 then (1 : ℝ) else 0 := rfl

@[simp, grind =]
theorem coxianAlpha_apply (n : ℕ) (i : Fin n) :
    coxianAlpha n i = if i.val = 0 then 1 else 0 := rfl

/-- For `0 < n`, `coxianAlpha n` is a valid probability vector. -/
theorem isProbVec_coxianAlpha {n : ℕ} (hn : 0 < n) : IsProbVec (coxianAlpha n) := by
  rw [isProbVec_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [coxianAlpha_apply]; split_ifs <;> norm_num
  · rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp
    · intro i _ hi; have hval : i.val ≠ 0 := fun hv ↦ hi (Fin.ext hv); simp [hval]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- The **Coxian upper-bidiagonal subgenerator matrix** of order `n`, with diagonal entries
`-lam i`, superdiagonal entries `p i * lam i` at `j.val = i.val + 1`, and `0` elsewhere. -/
def coxianSubgenerator {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -lam i
    else if h : j.val = i.val + 1 then p ⟨i.val, by omega⟩ * lam i
    else 0

theorem coxianSubgenerator_def {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) :
    coxianSubgenerator lam p = Matrix.of fun i j ↦
      if i = j then -lam i
      else if h : j.val = i.val + 1 then p ⟨i.val, by omega⟩ * lam i
      else 0 := rfl

theorem coxianSubgenerator_apply {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) (i j : Fin n) :
    coxianSubgenerator lam p i j =
      if i = j then -lam i
      else if h : j.val = i.val + 1 then p ⟨i.val, by omega⟩ * lam i
      else 0 := rfl

@[simp, grind =]
theorem coxianSubgenerator_diag {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) (i : Fin n) :
    coxianSubgenerator lam p i i = -lam i := by simp [coxianSubgenerator_apply]

theorem coxianSubgenerator_of_val_eq_succ {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ)
    {i j : Fin n} (h : j.val = i.val + 1) :
    coxianSubgenerator lam p i j = p ⟨i.val, by omega⟩ * lam i := by
  have hne : i ≠ j := fun hij ↦ by have hv := congrArg Fin.val hij; omega
  simp [coxianSubgenerator_apply, hne, h]

@[simp, grind =]
theorem coxianSubgenerator_succ {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ)
    (i : Fin n) (hi : i.val + 1 < n) :
    coxianSubgenerator lam p i ⟨i.val + 1, hi⟩ = p ⟨i.val, by omega⟩ * lam i :=
  coxianSubgenerator_of_val_eq_succ lam p rfl

theorem coxianSubgenerator_of_ne {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ)
    {i j : Fin n} (hij : i ≠ j) (hsucc : j.val ≠ i.val + 1) :
    coxianSubgenerator lam p i j = 0 := by simp [coxianSubgenerator_apply, hij, hsucc]

/-- `coxianSubgenerator lam p` is upper triangular (`BlockTriangular id`). -/
theorem isUpperTriangular_coxianSubgenerator {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) :
    (coxianSubgenerator lam p).BlockTriangular id := fun i j hij ↦ by
  change j < i at hij
  exact coxianSubgenerator_of_ne lam p (ne_of_gt hij) (by omega)

/-- Exact determinant of `coxianSubgenerator`: `det T = ∏ i, (-lam i)`. -/
@[simp]
theorem det_coxianSubgenerator {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) :
    (coxianSubgenerator lam p).det = ∏ i : Fin n, (-lam i) := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_coxianSubgenerator lam p)]; simp

/-- **Non-terminal phase absorption rate**: for `i.val + 1 < n`, the exit rate from phase `i` to
the absorbing state equals `(1 - p i) * lam i`. -/
theorem phExitRates_coxianSubgenerator_of_lt {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ)
    (i : Fin n) (hi : i.val + 1 < n) :
    phExitRates (coxianSubgenerator lam p) i = (1 - p ⟨i.val, by omega⟩) * lam i := by
  rw [phExitRates_apply]
  let j₁ : Fin n := ⟨i.val + 1, hi⟩
  have hj₁_ne : j₁ ≠ i := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₁] at hv; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hj₁_ne, Finset.mem_univ j₁⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase i).erase j₁, coxianSubgenerator lam p i j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_ne_j₁ : j ≠ j₁ := (Finset.mem_erase.mp hj).1
    have hj_ne_i : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    exact coxianSubgenerator_of_ne lam p hj_ne_i.symm fun hv ↦ hj_ne_j₁ (Fin.ext hv)
  rw [hrest, add_zero, coxianSubgenerator_diag, coxianSubgenerator_succ]; ring

/-- **Terminal phase absorption rate**: for `i.val + 1 = n`, the exit rate from the last phase `i`
to the absorbing state equals `lam i`. -/
theorem phExitRates_coxianSubgenerator_last {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ)
    (i : Fin n) (hi : i.val + 1 = n) :
    phExitRates (coxianSubgenerator lam p) i = lam i := by
  rw [phExitRates_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; exact coxianSubgenerator_of_ne lam p hji.symm (by omega)
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

private lemma vecMul_coxianAlpha {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) :
    coxianAlpha n ᵥ* M = fun j ↦ M ⟨0, hn⟩ j := by
  ext j; rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro k _ hk; have hval : k.val ≠ 0 := fun hv ↦ hk (Fin.ext hv); simp [hval]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma continuous_coxian_density_core {n : ℕ} (α : Fin n → ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun x : ℝ ↦ (α ᵥ* NormedSpace.exp (x • T)) ⬝ᵥ phExitRates T := by
  simp only [dotProduct, Matrix.vecMul]
  refine continuous_finsetSum _ fun j _ ↦ Continuous.mul ?_ continuous_const
  refine continuous_finsetSum _ fun k _ ↦ continuous_const.mul ?_
  exact continuous_iff_continuousAt.mpr fun x ↦
    (Matrix.hasDerivAt_exp_smul_const_apply T x k j).continuousAt

/-- Right-hand limit of the Coxian phase-type density at `0⁺` equals the initial phase exit rate
`phExitRates (coxianSubgenerator lam p) ⟨0, hn⟩`. -/
theorem tendsto_phDensity_coxian_nhdsWithin_zero {n : ℕ} (hn : 0 < n)
    (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) :
    Tendsto (phDensity (coxianAlpha n) (coxianSubgenerator lam p))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (phExitRates (coxianSubgenerator lam p) ⟨0, hn⟩)) := by
  let α := coxianAlpha n; let T := coxianSubgenerator lam p
  have hval0 : (α ᵥ* NormedSpace.exp ((0 : ℝ) • T)) ⬝ᵥ phExitRates T = phExitRates T ⟨0, hn⟩ := by
    rw [zero_smul, NormedSpace.exp_zero, vecMul_coxianAlpha hn, dotProduct,
      Finset.sum_eq_single ⟨0, hn⟩]
    · simp
    · intro j _ hj; simp [Matrix.one_apply_ne (Ne.symm hj)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  refine ((hval0 ▸ (continuous_coxian_density_core α T).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx; exact (phDensity_of_pos α T hx).symm

/-- For `2 ≤ n`, the Coxian density converges as `x → 0⁺` to `(1 - p 0) * lam 0`. -/
theorem tendsto_phDensity_coxian_nhdsWithin_zero_of_two_le {n : ℕ} (hn : 2 ≤ n)
    (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) :
    Tendsto (phDensity (coxianAlpha n) (coxianSubgenerator lam p))
      (nhdsWithin 0 (Ioi 0)) (𝓝 ((1 - p ⟨0, by omega⟩) * lam ⟨0, by omega⟩)) := by
  have ht := tendsto_phDensity_coxian_nhdsWithin_zero (by omega) lam p
  rwa [phExitRates_coxianSubgenerator_of_lt lam p ⟨0, by omega⟩ (by dsimp; omega)] at ht

/-- For `2 ≤ n` and valid Coxian parameters `(lam, p)`, `(1 - p 0) * lam 0 > 0`. -/
theorem IsValidCoxianParams.initial_density_pos_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {lam : Fin n → ℝ} {p : Fin (n - 1) → ℝ} (h : IsValidCoxianParams lam p) :
    0 < (1 - p ⟨0, by omega⟩) * lam ⟨0, by omega⟩ :=
  mul_pos (sub_pos.mpr (h.2 ⟨0, by omega⟩).2) (h.1 ⟨0, by omega⟩)

/-- For `2 ≤ n` and valid Coxian parameters `(lam, p)`, the Coxian density converges as `x → 0⁺`
to the strictly positive limit `(1 - p 0) * lam 0 > 0`. -/
theorem IsValidCoxianParams.tendsto_phDensity_coxian_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {lam : Fin n → ℝ} {p : Fin (n - 1) → ℝ} (h : IsValidCoxianParams lam p) :
    Tendsto (phDensity (coxianAlpha n) (coxianSubgenerator lam p))
      (nhdsWithin 0 (Ioi 0)) (𝓝 ((1 - p ⟨0, by omega⟩) * lam ⟨0, by omega⟩)) ∧
    0 < (1 - p ⟨0, by omega⟩) * lam ⟨0, by omega⟩ :=
  ⟨tendsto_phDensity_coxian_nhdsWithin_zero_of_two_le hn lam p, h.initial_density_pos_of_two_le hn⟩

/-- For `n = 1` with `0 < lam 0`, the Coxian density converges as `x → 0⁺` to `lam 0 > 0`. -/
theorem tendsto_phDensity_coxian_fin_one_nhdsWithin_zero
    {lam : Fin 1 → ℝ} (hlam : 0 < lam 0) (p : Fin 0 → ℝ) :
    Tendsto (phDensity (coxianAlpha 1) (coxianSubgenerator lam p))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (lam 0)) ∧ 0 < lam 0 := by
  have ht := tendsto_phDensity_coxian_nhdsWithin_zero Nat.one_pos lam p
  rw [phExitRates_coxianSubgenerator_last lam p ⟨0, Nat.one_pos⟩ rfl] at ht
  exact ⟨ht, hlam⟩

/-- Every extended Coxian parameter pair `(lam, p)` (`0 < lam j`, `0 ≤ p j ≤ 1`) defines a valid
subgenerator matrix `coxianSubgenerator lam p`. -/
theorem IsExtendedCoxianParams.isSubgenerator_coxianSubgenerator {n : ℕ}
    {lam : Fin n → ℝ} {p : Fin (n - 1) → ℝ} (h : IsExtendedCoxianParams lam p) :
    IsSubgenerator (coxianSubgenerator lam p) := by
  rw [isSubgenerator_iff]
  refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩
  · by_cases hsucc : j.val = i.val + 1
    · rw [coxianSubgenerator_of_val_eq_succ lam p hsucc]
      exact mul_nonneg (h.2 ⟨i.val, by omega⟩).1 (h.1 i).le
    · rw [coxianSubgenerator_of_ne lam p hij hsucc]
  · have hrow : ∑ j, coxianSubgenerator lam p i j =
        -phExitRates (coxianSubgenerator lam p) i := by rw [phExitRates_apply, neg_neg]
    rw [hrow]
    by_cases hi : i.val + 1 < n
    · rw [phExitRates_coxianSubgenerator_of_lt lam p i hi]
      have hnn : 0 ≤ (1 - p ⟨i.val, by omega⟩) * lam i :=
        mul_nonneg (sub_nonneg.mpr (h.2 ⟨i.val, by omega⟩).2) (h.1 i).le
      linarith
    · rw [phExitRates_coxianSubgenerator_last lam p i (by omega)]; linarith [h.1 i]
  · rw [det_coxianSubgenerator]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ neg_ne_zero.mpr (h.1 i).ne'

/-- Every valid Coxian parameter pair `(lam, p)` defines a valid subgenerator matrix. -/
theorem IsValidCoxianParams.isSubgenerator_coxianSubgenerator {n : ℕ}
    {lam : Fin n → ℝ} {p : Fin (n - 1) → ℝ} (h : IsValidCoxianParams lam p) :
    IsSubgenerator (coxianSubgenerator lam p) :=
  h.isExtendedCoxianParams.isSubgenerator_coxianSubgenerator

/-- For `0 < n`, every extended Coxian parameter pair `(lam, p)` defines a valid Markovian
phase-type representation `(coxianAlpha n, coxianSubgenerator lam p)`. -/
theorem IsExtendedCoxianParams.isMarkovianPH_coxian {n : ℕ}
    {lam : Fin n → ℝ} {p : Fin (n - 1) → ℝ} (hn : 0 < n) (h : IsExtendedCoxianParams lam p) :
    IsMarkovianPH (coxianAlpha n) (coxianSubgenerator lam p) :=
  isMarkovianPH_iff.mpr ⟨isProbVec_coxianAlpha hn, h.isSubgenerator_coxianSubgenerator⟩

/-- For `0 < n`, every valid Coxian parameter pair `(lam, p)` defines a valid Markovian phase-type
representation `(coxianAlpha n, coxianSubgenerator lam p)`. -/
theorem IsValidCoxianParams.isMarkovianPH_coxian {n : ℕ}
    {lam : Fin n → ℝ} {p : Fin (n - 1) → ℝ} (hn : 0 < n) (h : IsValidCoxianParams lam p) :
    IsMarkovianPH (coxianAlpha n) (coxianSubgenerator lam p) :=
  h.isExtendedCoxianParams.isMarkovianPH_coxian hn

/-- The **$i$-th raw moment of a Coxian representation** $\mu^C_i(\bm{\lambda}, \bm{p}) =
i! (-1)^i \bm{\alpha} \bm{T}^{-i} \mathds{1}_n$. -/
noncomputable def coxianMoment {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) (i : ℕ) : ℝ :=
  phMatrixMoment (coxianAlpha n) (coxianSubgenerator lam p) i

theorem coxianMoment_def {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) (i : ℕ) :
    coxianMoment lam p i = phMatrixMoment (coxianAlpha n) (coxianSubgenerator lam p) i := rfl

/-- Strict positivity of all raw moments `coxianMoment lam p i` for valid Coxian parameters of
positive order `0 < n`. -/
theorem IsValidCoxianParams.coxianMoment_pos {n : ℕ} {lam : Fin n → ℝ} {p : Fin (n - 1) → ℝ}
    (hn : 0 < n) (h : IsValidCoxianParams lam p) (i : ℕ) : 0 < coxianMoment lam p i :=
  (h.isMarkovianPH_coxian hn).phMatrixMoment_pos i

end CoxianRepresentation

/-! ### 2. Serial Chain and Survival-Product Intertwining API -/

section SerialIntertwining

/-- The **pure serial bidiagonal subgenerator** of order `n` (`coxianSubgenerator lam 1`), having
`-lam i` on the diagonal and `+lam i` on the superdiagonal `j.val = i.val + 1`. -/
def serialSubgenerator {n : ℕ} (lam : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  coxianSubgenerator lam (fun _ ↦ 1)

theorem serialSubgenerator_def {n : ℕ} (lam : Fin n → ℝ) :
    serialSubgenerator lam = coxianSubgenerator lam (fun _ ↦ 1) := rfl

@[simp, grind =]
theorem serialSubgenerator_diag {n : ℕ} (lam : Fin n → ℝ) (i : Fin n) :
    serialSubgenerator lam i i = -lam i := by simp [serialSubgenerator_def]

@[simp, grind =]
theorem serialSubgenerator_succ {n : ℕ} (lam : Fin n → ℝ) (i : Fin n) (hi : i.val + 1 < n) :
    serialSubgenerator lam i ⟨i.val + 1, hi⟩ = lam i := by simp [serialSubgenerator_def]

theorem serialSubgenerator_of_ne {n : ℕ} (lam : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) (hsucc : j.val ≠ i.val + 1) : serialSubgenerator lam i j = 0 :=
  coxianSubgenerator_of_ne lam (fun _ ↦ 1) hij hsucc

/-- Whenever `0 < lam j` for all `j`, `serialSubgenerator lam` is a valid subgenerator. -/
theorem isSubgenerator_serialSubgenerator {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) :
    IsSubgenerator (serialSubgenerator lam) :=
  IsExtendedCoxianParams.isSubgenerator_coxianSubgenerator ⟨hlam, fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩

/-- The **prefix continuation-probability product** $\prod_{j < r} p_j$ giving the probability of
reaching phase `r` before absorption. -/
def coxianSurvivalProd {n : ℕ} (p : Fin (n - 1) → ℝ) (r : Fin n) : ℝ :=
  ∏ j : Fin r.val, p ⟨j.val, by omega⟩

theorem coxianSurvivalProd_def {n : ℕ} (p : Fin (n - 1) → ℝ) (r : Fin n) :
    coxianSurvivalProd p r = ∏ j : Fin r.val, p ⟨j.val, by omega⟩ := rfl

@[simp, grind =]
theorem coxianSurvivalProd_zero {n : ℕ} (p : Fin (n - 1) → ℝ) (hn : 0 < n) :
    coxianSurvivalProd p ⟨0, hn⟩ = 1 := by simp [coxianSurvivalProd_def]

/-- One-step multiplicative recurrence for `coxianSurvivalProd`:
`coxianSurvivalProd p ⟨r + 1, h⟩ = coxianSurvivalProd p ⟨r, _⟩ * p ⟨r, _⟩`. -/
theorem coxianSurvivalProd_succ {n : ℕ} (p : Fin (n - 1) → ℝ) (r : ℕ) (h : r + 1 < n) :
    coxianSurvivalProd p ⟨r + 1, h⟩ =
      coxianSurvivalProd p ⟨r, by omega⟩ * p ⟨r, by omega⟩ := by
  simp only [coxianSurvivalProd_def, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]

/-- Nonnegativity of `coxianSurvivalProd p r` for extended Coxian parameters. -/
theorem IsExtendedCoxianParams.coxianSurvivalProd_nonneg {n : ℕ} {lam : Fin n → ℝ}
    {p : Fin (n - 1) → ℝ} (h : IsExtendedCoxianParams lam p) (r : Fin n) :
    0 ≤ coxianSurvivalProd p r :=
  Finset.prod_nonneg fun j _ ↦ (h.2 ⟨j.val, by omega⟩).1

/-- Antitonicity of `coxianSurvivalProd p` when `0 ≤ p j ≤ 1`. -/
theorem IsExtendedCoxianParams.coxianSurvivalProd_antitone {n : ℕ} {lam : Fin n → ℝ}
    {p : Fin (n - 1) → ℝ} (h : IsExtendedCoxianParams lam p) :
    Antitone (coxianSurvivalProd p) := by
  have hstep : ∀ k : ℕ, (hk : k + 1 < n) →
      coxianSurvivalProd p ⟨k + 1, hk⟩ ≤ coxianSurvivalProd p ⟨k, by omega⟩ := fun k hk ↦ by
    rw [coxianSurvivalProd_succ]
    exact mul_le_of_le_one_right (h.coxianSurvivalProd_nonneg ⟨k, by omega⟩)
      (h.2 ⟨k, by omega⟩).2
  intro i j hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hij)
  have haux : ∀ m : ℕ, (hm : i.val + m < n) →
      coxianSurvivalProd p ⟨i.val + m, hm⟩ ≤ coxianSurvivalProd p i := by
    intro m; induction m with
    | zero =>
      intro hm; rw [show (⟨i.val + 0, hm⟩ : Fin n) = i from Fin.ext (Nat.add_zero i.val)]
    | succ m ih => intro hm; exact (hstep (i.val + m) hm).trans (ih (by omega))
  rw [show j = ⟨i.val + d, by omega⟩ from Fin.ext hd]
  exact haux d (by omega)

/-- **Exact Coxian–Serial Subgenerator Intertwining Identity**:
`diagonal (coxianSurvivalProd p) * coxianSubgenerator lam p =
serialSubgenerator lam * diagonal (coxianSurvivalProd p)`, requiring no invertibility of `p`. -/
theorem diagonal_coxianSurvivalProd_mul_coxianSubgenerator {n : ℕ}
    (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) :
    Matrix.diagonal (coxianSurvivalProd p) * coxianSubgenerator lam p =
      serialSubgenerator lam * Matrix.diagonal (coxianSurvivalProd p) := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hij : i = j
  · subst hij; simp [mul_comm]
  · by_cases hsucc : j.val = i.val + 1
    · rw [coxianSubgenerator_of_val_eq_succ lam p hsucc, serialSubgenerator_def,
        coxianSubgenerator_of_val_eq_succ lam _ hsucc]
      have hprod : coxianSurvivalProd p j = coxianSurvivalProd p i * p ⟨i.val, by omega⟩ :=
        (congrArg (coxianSurvivalProd p) (Fin.ext hsucc : j = ⟨i.val + 1, by omega⟩)).trans
          (coxianSurvivalProd_succ p i.val (by omega))
      rw [hprod]; ring
    · rw [coxianSubgenerator_of_ne lam p hij hsucc, serialSubgenerator_of_ne lam hij hsucc,
        mul_zero, zero_mul]

private lemma diagonal_mul_pow_of_intertwine {n : ℕ} {d : Fin n → ℝ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (h : Matrix.diagonal d * A = B * Matrix.diagonal d) :
    ∀ m : ℕ, Matrix.diagonal d * (A ^ m) = (B ^ m) * Matrix.diagonal d
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, pow_succ, ← Matrix.mul_assoc, diagonal_mul_pow_of_intertwine h m,
        Matrix.mul_assoc, h, ← Matrix.mul_assoc]

/-- **Matrix Exponential Intertwining Identity**: for all `x : ℝ`,
`diagonal (coxianSurvivalProd p) * exp (x • coxianSubgenerator lam p) =
exp (x • serialSubgenerator lam) * diagonal (coxianSurvivalProd p)`. -/
theorem diagonal_coxianSurvivalProd_mul_exp_coxianSubgenerator {n : ℕ}
    (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) (x : ℝ) :
    Matrix.diagonal (coxianSurvivalProd p) * NormedSpace.exp (x • coxianSubgenerator lam p) =
      NormedSpace.exp (x • serialSubgenerator lam) * Matrix.diagonal (coxianSurvivalProd p) := by
  let d := coxianSurvivalProd p
  let A := x • coxianSubgenerator lam p
  let B := x • serialSubgenerator lam
  have hint : Matrix.diagonal d * A = B * Matrix.diagonal d := by
    dsimp [A, B, d]
    rw [Matrix.mul_smul, diagonal_coxianSurvivalProd_mul_coxianSubgenerator, Matrix.smul_mul]
  have hpow := diagonal_mul_pow_of_intertwine hint
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, exp_apply_eq_tsum A i j, exp_apply_eq_tsum B i j,
    ← tsum_mul_left, ← tsum_mul_right]
  congr 1; ext m
  have hm := congrFun (congrFun (hpow m) i) j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hm
  calc d i * (((m.factorial : ℝ)⁻¹) * (A ^ m) i j)
      = ((m.factorial : ℝ)⁻¹) * (d i * (A ^ m) i j) := by ring
    _ = ((m.factorial : ℝ)⁻¹) * ((B ^ m) i j * d j) := by rw [hm]
    _ = ((m.factorial : ℝ)⁻¹) * (B ^ m) i j * d j := by ring

/-- **Row-0 Transition Probability Formula**: starting from phase `0`, the state-`r` occupancy
probability at time `x` factors into `coxianSurvivalProd p r` times the pure serial transition
probability. -/
theorem exp_coxianSubgenerator_zero_apply {n : ℕ} (hn : 0 < n)
    (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) (x : ℝ) (r : Fin n) :
    NormedSpace.exp (x • coxianSubgenerator lam p) ⟨0, hn⟩ r =
      coxianSurvivalProd p r * NormedSpace.exp (x • serialSubgenerator lam) ⟨0, hn⟩ r := by
  have hmat := congrFun (congrFun
    (diagonal_coxianSurvivalProd_mul_exp_coxianSubgenerator lam p x) ⟨0, hn⟩) r
  rwa [Matrix.diagonal_mul, Matrix.mul_diagonal, coxianSurvivalProd_zero p hn, one_mul,
    mul_comm] at hmat

/-- **Coxian Survival Decomposition**: for `0 < n` and `0 ≤ x`, the survival function of
`(coxianAlpha n, coxianSubgenerator lam p)` is the `coxianSurvivalProd p`-weighted sum of the
pure serial state probabilities. -/
theorem phSurvival_coxian_eq_sum_serial {n : ℕ} (hn : 0 < n)
    (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    phSurvival (coxianAlpha n) (coxianSubgenerator lam p) x =
      ∑ r : Fin n,
        coxianSurvivalProd p r * NormedSpace.exp (x • serialSubgenerator lam) ⟨0, hn⟩ r := by
  rw [phSurvival_of_nonneg _ _ hx, vecMul_coxianAlpha hn, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [onesVec_apply, mul_one, exp_coxianSubgenerator_zero_apply hn lam p x r]

/-- **Converse Survival-Cone Realization Lemma**: any nonnegative antitone sequence `s : Fin n → ℝ`
with `s ⟨0, hn⟩ = 1` is realized as `coxianSurvivalProd p` for an explicit extended Coxian
parameter pair `(lam, p)` whenever `∀ j, 0 < lam j`. -/
theorem exists_extendedCoxianParams_of_antitone_survival {n : ℕ} (hn : 0 < n)
    {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) {s : Fin n → ℝ}
    (hs0 : s ⟨0, hn⟩ = 1) (hanti : Antitone s) (hnonneg : ∀ i, 0 ≤ s i) :
    ∃ p : Fin (n - 1) → ℝ,
      IsExtendedCoxianParams lam p ∧ ∀ r : Fin n, coxianSurvivalProd p r = s r := by
  let p : Fin (n - 1) → ℝ := fun j ↦
    if s ⟨j.val, by omega⟩ = 0 then 0 else s ⟨j.val + 1, by omega⟩ / s ⟨j.val, by omega⟩
  refine ⟨p, ⟨hlam, fun j ↦ ?_⟩, ?_⟩
  · dsimp [p]; split_ifs with hsj
    · exact ⟨le_rfl, zero_le_one⟩
    · have hs_pos : 0 < s ⟨j.val, by omega⟩ :=
        lt_of_le_of_ne (hnonneg ⟨j.val, by omega⟩) (Ne.symm hsj)
      have hle : s ⟨j.val + 1, by omega⟩ ≤ s ⟨j.val, by omega⟩ :=
        hanti (Fin.le_iff_val_le_val.mpr (Nat.le_succ j.val))
      exact ⟨div_nonneg (hnonneg _) hs_pos.le, (div_le_one hs_pos).mpr hle⟩
  · have haux : ∀ k : ℕ, (hk : k < n) → coxianSurvivalProd p ⟨k, hk⟩ = s ⟨k, hk⟩ := by
      intro k; induction k with
      | zero =>
        intro hk
        rw [coxianSurvivalProd_zero, show (⟨0, hk⟩ : Fin n) = ⟨0, hn⟩ from rfl, hs0]
      | succ k ih =>
        intro hk1
        have hk : k < n := by omega
        rw [coxianSurvivalProd_succ, ih hk]; dsimp [p]; split_ifs with hsk
        · have hle : s ⟨k + 1, hk1⟩ ≤ s ⟨k, hk⟩ :=
            hanti (Fin.le_iff_val_le_val.mpr (Nat.le_succ k))
          rw [hsk, le_antisymm (hle.trans_eq hsk) (hnonneg ⟨k + 1, hk1⟩), mul_zero]
        · exact mul_div_cancel₀ (s ⟨k + 1, hk1⟩) hsk
    exact fun r ↦ haux r.val r.isLt

end SerialIntertwining

/-! ### 3. Unconstrained Re-parametrization $\phi$, Exact Image, Counterexample, and Loss -/

section UnconstrainedReparametrization

/-- The **unconstrained Coxian parameter domain**
$(\mathbb{R} \setminus \{0\})^n \times \mathbb{R}^{n - 1}$. -/
def coxianParamDomain (n : ℕ) : Set ((Fin n → ℝ) × (Fin (n - 1) → ℝ)) := {q | ∀ j, q.1 j ≠ 0}

theorem coxianParamDomain_def (n : ℕ) :
    coxianParamDomain n = {q : (Fin n → ℝ) × (Fin (n - 1) → ℝ) | ∀ j, q.1 j ≠ 0} := rfl

@[simp, grind =]
theorem mem_coxianParamDomain_iff {n : ℕ} {q : (Fin n → ℝ) × (Fin (n - 1) → ℝ)} :
    q ∈ coxianParamDomain n ↔ ∀ j, q.1 j ≠ 0 := Iff.rfl

/-- `coxianParamDomain n` is an open subset of $(\mathbb{R}^n) \times \mathbb{R}^{n - 1}$. -/
theorem isOpen_coxianParamDomain (n : ℕ) : IsOpen (coxianParamDomain n) := by
  have heq : coxianParamDomain n =
      ⋂ j : Fin n, {q : (Fin n → ℝ) × (Fin (n - 1) → ℝ) | q.1 j ≠ 0} := by ext q; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_ne_fun ((continuous_apply j).comp continuous_fst) continuous_const

private lemma coxianParamDomain_nonempty (n : ℕ) : (coxianParamDomain n).Nonempty :=
  ⟨(fun _ ↦ 1, fun _ ↦ 0), fun _ ↦ one_ne_zero⟩

/-- Intensity component $\phi_{\lambda}(\bm{\gamma}, \bm{u})_j = \gamma_j^2$ of the Coxian
re-parametrization. -/
def phiLambda {n : ℕ} (γ : Fin n → ℝ) (_u : Fin (n - 1) → ℝ) : Fin n → ℝ := fun j ↦ γ j ^ 2

theorem phiLambda_def {n : ℕ} (γ : Fin n → ℝ) (u : Fin (n - 1) → ℝ) :
    phiLambda γ u = fun j ↦ γ j ^ 2 := rfl

@[simp, grind =]
theorem phiLambda_apply {n : ℕ} (γ : Fin n → ℝ) (u : Fin (n - 1) → ℝ) (j : Fin n) :
    phiLambda γ u j = γ j ^ 2 := rfl

/-- Continuation-probability component $\phi_p(\bm{\gamma}, \bm{u})_j = \sigma(u_j)$ of the Coxian
re-parametrization. -/
noncomputable def phiP {n : ℕ} (_γ : Fin n → ℝ) (u : Fin (n - 1) → ℝ) : Fin (n - 1) → ℝ :=
  fun j ↦ Real.sigmoid (u j)

theorem phiP_def {n : ℕ} (γ : Fin n → ℝ) (u : Fin (n - 1) → ℝ) :
    phiP γ u = fun j ↦ Real.sigmoid (u j) := rfl

@[simp, grind =]
theorem phiP_apply {n : ℕ} (γ : Fin n → ℝ) (u : Fin (n - 1) → ℝ) (j : Fin (n - 1)) :
    phiP γ u j = Real.sigmoid (u j) := rfl

/-- Bundled **Coxian re-parametrization map**
$\phi(\bm{\gamma}, \bm{u}) = (\phi_{\lambda}(\bm{\gamma}, \bm{u}), \phi_p(\bm{\gamma}, \bm{u}))$. -/
noncomputable def phiMap {n : ℕ} (q : (Fin n → ℝ) × (Fin (n - 1) → ℝ)) :
    (Fin n → ℝ) × (Fin (n - 1) → ℝ) := (phiLambda q.1 q.2, phiP q.1 q.2)

theorem phiMap_def {n : ℕ} (q : (Fin n → ℝ) × (Fin (n - 1) → ℝ)) :
    phiMap q = (phiLambda q.1 q.2, phiP q.1 q.2) := rfl

@[simp, grind =]
theorem phiMap_fst {n : ℕ} (q : (Fin n → ℝ) × (Fin (n - 1) → ℝ)) :
    (phiMap q).1 = phiLambda q.1 q.2 := rfl

@[simp, grind =]
theorem phiMap_snd {n : ℕ} (q : (Fin n → ℝ) × (Fin (n - 1) → ℝ)) :
    (phiMap q).2 = phiP q.1 q.2 := rfl

/-- Smoothness (`ContDiff ℝ k` for every `k : ℕ∞ω`) of `phiMap`. -/
theorem contDiff_phiMap {n : ℕ} (k : ℕ∞ω) : ContDiff ℝ k (phiMap (n := n)) := by
  refine ContDiff.prodMk (contDiff_pi.mpr fun j ↦ ?_) (contDiff_pi.mpr fun j ↦ ?_)
  · have hfst : ContDiff ℝ k (fun q : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦ q.1 j) :=
      (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).comp contDiff_fst
    exact hfst.pow 2
  · have hsnd : ContDiff ℝ k (fun q : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦ q.2 j) :=
      (contDiff_apply ℝ (fun _ : Fin (n - 1) ↦ ℝ) j).comp contDiff_snd
    exact (contDiff_sigmoid.of_le le_top).comp hsnd

/-- Explicit right-inverse $(\sqrt{\bm{\lambda}}, \mathrm{logit}(\bm{p}))$ of `phiMap` on strictly
interior Coxian parameters. -/
noncomputable def phiRightInv {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) :
    (Fin n → ℝ) × (Fin (n - 1) → ℝ) :=
  (fun j ↦ Real.sqrt (lam j), fun j ↦ Real.log (p j / (1 - p j)))

theorem phiRightInv_def {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) :
    phiRightInv lam p = (fun j ↦ Real.sqrt (lam j), fun j ↦ Real.log (p j / (1 - p j))) := rfl

@[simp, grind =]
theorem phiRightInv_fst_apply {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ) (j : Fin n) :
    (phiRightInv lam p).1 j = Real.sqrt (lam j) := rfl

@[simp, grind =]
theorem phiRightInv_snd_apply {n : ℕ} (lam : Fin n → ℝ) (p : Fin (n - 1) → ℝ)
    (j : Fin (n - 1)) : (phiRightInv lam p).2 j = Real.log (p j / (1 - p j)) := rfl

/-- `phiRightInv` maps strictly interior Coxian parameters into `coxianParamDomain n`. -/
theorem IsInteriorCoxianParams.phiRightInv_mem_coxianParamDomain {n : ℕ}
    {lam : Fin n → ℝ} {p : Fin (n - 1) → ℝ} (h : IsInteriorCoxianParams lam p) :
    phiRightInv lam p ∈ coxianParamDomain n := fun j ↦ (Real.sqrt_pos.mpr (h.1 j)).ne'

/-- `phiRightInv` is an exact right-inverse to `phiMap` on `IsInteriorCoxianParams`. -/
theorem IsInteriorCoxianParams.phiMap_phiRightInv {n : ℕ}
    {lam : Fin n → ℝ} {p : Fin (n - 1) → ℝ} (h : IsInteriorCoxianParams lam p) :
    phiMap (phiRightInv lam p) = (lam, p) := by
  ext j
  · simp [Real.sq_sqrt (h.1 j).le]
  · simp [Real.sigmoid_log_div_one_sub (h.2 j).1 (h.2 j).2]

/-- Every point in `coxianParamDomain n` maps under `phiMap` to strictly interior Coxian
parameters. -/
theorem isInteriorCoxianParams_of_mem_coxianParamDomain {n : ℕ}
    {q : (Fin n → ℝ) × (Fin (n - 1) → ℝ)} (hq : q ∈ coxianParamDomain n) :
    IsInteriorCoxianParams (phiMap q).1 (phiMap q).2 :=
  ⟨fun j ↦ sq_pos_of_ne_zero (hq j),
    fun j ↦ ⟨Real.sigmoid_pos (q.2 j), Real.sigmoid_lt_one (q.2 j)⟩⟩

/-- **Exact Image Characterization of $\phi$**: the image of `coxianParamDomain n` under `phiMap`
is precisely `{r | IsInteriorCoxianParams r.1 r.2}`. -/
theorem image_phiMap_coxianParamDomain (n : ℕ) :
    phiMap '' coxianParamDomain n = {r | IsInteriorCoxianParams r.1 r.2} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩; exact isInteriorCoxianParams_of_mem_coxianParamDomain hq
  · intro r hr
    exact ⟨phiRightInv r.1 r.2, hr.phiRightInv_mem_coxianParamDomain, hr.phiMap_phiRightInv⟩

/-- **Forward Soundness of $\phi$**: every image point of `coxianParamDomain n` under `phiMap` is a
valid Coxian parameter pair (`IsValidCoxianParams`). -/
theorem isValidCoxianParams_of_mem_image_phiMap {n : ℕ}
    {r : (Fin n → ℝ) × (Fin (n - 1) → ℝ)} (hr : r ∈ phiMap '' coxianParamDomain n) :
    IsValidCoxianParams r.1 r.2 := by
  rw [image_phiMap_coxianParamDomain] at hr; exact hr.isValidCoxianParams

/-- Explicit `Fin 2` intensity vector `![1, 2]` for the boundary Coxian counterexample. -/
def coxianZeroPCounterexampleLam : Fin 2 → ℝ := ![1, 2]

/-- Explicit `Fin 1` continuation probability vector `![0]` for the boundary Coxian
counterexample. -/
def coxianZeroPCounterexampleP : Fin 1 → ℝ := ![0]

/-- `(coxianZeroPCounterexampleLam, coxianZeroPCounterexampleP)` satisfies `IsValidCoxianParams`. -/
theorem isValidCoxianParams_coxianZeroPCounterexample :
    IsValidCoxianParams coxianZeroPCounterexampleLam coxianZeroPCounterexampleP := by
  rw [isValidCoxianParams_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j <;> norm_num [coxianZeroPCounterexampleLam]
  · fin_cases j; norm_num [coxianZeroPCounterexampleP]

/-- `(coxianAlpha 2, coxianSubgenerator coxianZeroPCounterexampleLam coxianZeroPCounterexampleP)`
is a genuine order-2 Markovian phase-type representation. -/
theorem isMarkovianPH_coxianZeroPCounterexample :
    IsMarkovianPH (coxianAlpha 2)
      (coxianSubgenerator coxianZeroPCounterexampleLam coxianZeroPCounterexampleP) :=
  isValidCoxianParams_coxianZeroPCounterexample.isMarkovianPH_coxian (by decide)

/-- **Boundary Non-Surjectivity Witness on `Fin 2`**: the valid Coxian parameter pair
`(! [1, 2], ! [0])` does not lie in `phiMap '' coxianParamDomain 2` because `0 < Real.sigmoid u`
for every `u : ℝ`. -/
theorem coxianZeroPCounterexample_notMem_image_phiMap :
    (coxianZeroPCounterexampleLam, coxianZeroPCounterexampleP) ∉
      phiMap '' coxianParamDomain 2 := by
  rw [image_phiMap_coxianParamDomain, mem_ofPred_eq]
  intro hint
  have hp0 : 0 < coxianZeroPCounterexampleP 0 := (hint.2 0).1
  simp [coxianZeroPCounterexampleP] at hp0

/-- **Closure Density of the $\phi$-Image**: every extended Coxian parameter pair `(lam, p)`
($\lambda_j > 0$, $0 \le p_j \le 1$) lies in `closure (phiMap '' coxianParamDomain n)`. -/
theorem IsExtendedCoxianParams.mem_closure_image_phiMap {n : ℕ}
    {lam : Fin n → ℝ} {p : Fin (n - 1) → ℝ} (h : IsExtendedCoxianParams lam p) :
    (lam, p) ∈ closure (phiMap '' coxianParamDomain n) := by
  let pSeq : ℕ → Fin (n - 1) → ℝ := fun k j ↦ (((k : ℝ) + 1) * p j + 1) / ((k : ℝ) + 3)
  have hmem : ∀ k : ℕ, (lam, pSeq k) ∈ phiMap '' coxianParamDomain n := fun k ↦ by
    rw [image_phiMap_coxianParamDomain, mem_ofPred_eq, isInteriorCoxianParams_iff]
    refine ⟨h.1, fun j ↦ ?_⟩
    have hden : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    have hnum_pos : (0 : ℝ) < ((k : ℝ) + 1) * p j + 1 := by
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) (h.2 j).1]
    have hnum_lt : ((k : ℝ) + 1) * p j + 1 < (k : ℝ) + 3 := by
      linarith [mul_le_mul_of_nonneg_left (h.2 j).2 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    exact ⟨div_pos hnum_pos hden, (div_lt_one hden).mpr hnum_lt⟩
  have htend : Tendsto (fun k : ℕ ↦ (lam, pSeq k)) atTop (𝓝 (lam, p)) := by
    refine tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun j ↦ ?_)
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
    have hlin : Tendsto (fun k : ℕ ↦ (1 - 2 * ((k : ℝ) + 3)⁻¹) * p j + ((k : ℝ) + 3)⁻¹)
        atTop (𝓝 ((1 - 2 * 0) * p j + 0)) :=
      ((tendsto_const_nhds.sub (hinv.const_mul 2)).mul_const (p j)).add hinv
    simp only [mul_zero, sub_zero, one_mul, add_zero] at hlin
    refine hlin.congr fun k ↦ ?_
    have hne : ((k : ℝ) + 3) ≠ 0 := by positivity
    dsimp [pSeq]; field_simp [hne]; ring
  exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

/-- Every valid Coxian parameter pair `(lam, p)` lies in
`closure (phiMap '' coxianParamDomain n)`. -/
theorem IsValidCoxianParams.mem_closure_image_phiMap {n : ℕ}
    {lam : Fin n → ℝ} {p : Fin (n - 1) → ℝ} (h : IsValidCoxianParams lam p) :
    (lam, p) ∈ closure (phiMap '' coxianParamDomain n) :=
  h.isExtendedCoxianParams.mem_closure_image_phiMap

/-- **Unconstrained Coxian Moment-Fitting Objective**:
$\sum_{k=0}^{l-1} w_k (\mu^C_{k+1}(\phi_{\lambda}(\bm{\gamma}, \bm{u}),
\phi_p(\bm{\gamma}, \bm{u})) - m_k)^2$. -/
noncomputable def unconstrainedCoxianMomentLoss {n l : ℕ} (w m : Fin l → ℝ)
    (γ : Fin n → ℝ) (u : Fin (n - 1) → ℝ) : ℝ :=
  ∑ k : Fin l, w k * (coxianMoment (phiLambda γ u) (phiP γ u) (k.val + 1) - m k) ^ 2

theorem unconstrainedCoxianMomentLoss_def {n l : ℕ} (w m : Fin l → ℝ)
    (γ : Fin n → ℝ) (u : Fin (n - 1) → ℝ) :
    unconstrainedCoxianMomentLoss w m γ u =
      ∑ k : Fin l, w k * (coxianMoment (phiLambda γ u) (phiP γ u) (k.val + 1) - m k) ^ 2 := rfl

@[simp, grind =]
theorem unconstrainedCoxianMomentLoss_eq_momentFitLoss {n l : ℕ} (w m : Fin l → ℝ)
    (γ : Fin n → ℝ) (u : Fin (n - 1) → ℝ) :
    unconstrainedCoxianMomentLoss w m γ u =
      momentFitLoss w m (coxianAlpha n) (coxianSubgenerator (phiLambda γ u) (phiP γ u)) := by
  simp [unconstrainedCoxianMomentLoss_def, momentFitLoss_def, coxianMoment_def]

/-- Nonnegativity of `unconstrainedCoxianMomentLoss` whenever `∀ k, 0 ≤ w k`. -/
theorem unconstrainedCoxianMomentLoss_nonneg {n l : ℕ} {w m : Fin l → ℝ} (hw : ∀ k, 0 ≤ w k)
    (γ : Fin n → ℝ) (u : Fin (n - 1) → ℝ) : 0 ≤ unconstrainedCoxianMomentLoss w m γ u := by
  rw [unconstrainedCoxianMomentLoss_eq_momentFitLoss]
  exact momentFitLoss_nonneg hw _ _

private lemma contDiffOn_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {k : ℕ∞ω} {s : Set E} {M : E → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ k (fun x ↦ M x i j) s) : ContDiffOn ℝ k (fun x ↦ (M x).det) s := by
  have heq : (fun x ↦ (M x).det) = fun x ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M x (σ i) i := by
    funext x; simp [Matrix.det_apply']
  rw [heq]; exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun i _ ↦ hM _ i)

private lemma contDiffOn_matrix_inv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {k : ℕ∞ω} {s : Set E} {M : E → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ k (fun x ↦ M x i j) s)
    (hdet : ∀ x ∈ s, (M x).det ≠ 0) (i j : Fin n) : ContDiffOn ℝ k (fun x ↦ (M x)⁻¹ i j) s := by
  have hinv_eq : (fun x ↦ (M x)⁻¹ i j) =
      fun x ↦ ((M x).det)⁻¹ * ((M x).updateRow j (Pi.single i 1)).det := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [hinv_eq]
  refine ((contDiffOn_matrix_det hM).inv hdet).mul (contDiffOn_matrix_det fun p q ↦ ?_)
  by_cases hpj : p = j
  · subst hpj; simp only [Matrix.updateRow_self]; exact contDiffOn_const
  · simp only [Matrix.updateRow_ne hpj]; exact hM p q

private lemma contDiffOn_matrix_pow_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {k : ℕ∞ω} {s : Set E} {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ k (fun x ↦ A x i j) s) :
    ∀ m : ℕ, ∀ i j : Fin n, ContDiffOn ℝ k (fun x ↦ (A x ^ m) i j) s
  | 0, _, _ => by simp only [pow_zero]; exact contDiffOn_const
  | m + 1, i, j => by
      have heq : (fun x ↦ (A x ^ (m + 1)) i j) = fun x ↦ ∑ r : Fin n, (A x ^ m) i r * A x r j := by
        funext x; rw [pow_succ, Matrix.mul_apply]
      rw [heq]; exact ContDiffOn.sum fun r _ ↦ (contDiffOn_matrix_pow_apply hA m i r).mul (hA r j)

private lemma contDiff_coxianSubgenerator_entry {n : ℕ} (k : ℕ∞ω) (i j : Fin n) :
    ContDiff ℝ k (fun r : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦ coxianSubgenerator r.1 r.2 i j) := by
  have hfst : ContDiff ℝ k (fun r : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦ r.1 i) :=
    (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp contDiff_fst
  by_cases hij : i = j
  · subst hij; simp only [coxianSubgenerator_diag]; exact hfst.neg
  · by_cases hsucc : j.val = i.val + 1
    · have hsnd : ContDiff ℝ k
          (fun r : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦ r.2 ⟨i.val, by omega⟩) :=
        (contDiff_apply ℝ (fun _ : Fin (n - 1) ↦ ℝ) ⟨i.val, by omega⟩).comp contDiff_snd
      rw [show (fun r : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦ coxianSubgenerator r.1 r.2 i j) =
        fun r ↦ r.2 ⟨i.val, by omega⟩ * r.1 i from
        funext fun r ↦ coxianSubgenerator_of_val_eq_succ r.1 r.2 hsucc]
      exact hsnd.mul hfst
    · rw [show (fun r : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦ coxianSubgenerator r.1 r.2 i j) =
        fun _ ↦ 0 from funext fun r ↦ coxianSubgenerator_of_ne r.1 r.2 hij hsucc]
      exact contDiff_const

private lemma contDiffOn_coxianMomentFitLoss {n l : ℕ} (w m : Fin l → ℝ) (k : ℕ∞ω) :
    ContDiffOn ℝ k (fun r : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦
      momentFitLoss w m (coxianAlpha n) (coxianSubgenerator r.1 r.2)) (coxianParamDomain n) := by
  have hM := fun i j : Fin n ↦ (contDiff_coxianSubgenerator_entry k i j).contDiffOn
    (s := coxianParamDomain n)
  have hdet : ∀ r ∈ coxianParamDomain n, (coxianSubgenerator r.1 r.2).det ≠ 0 := fun r hr ↦ by
    rw [det_coxianSubgenerator]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ neg_ne_zero.mpr (hr j)
  have hpow := contDiffOn_matrix_pow_apply (contDiffOn_matrix_inv_apply hM hdet)
  have hmom : ∀ d : ℕ, ContDiffOn ℝ k (fun r : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦
      phMatrixMoment (coxianAlpha n) (coxianSubgenerator r.1 r.2) d) (coxianParamDomain n) := by
    intro d
    rw [show (fun r : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦
        phMatrixMoment (coxianAlpha n) (coxianSubgenerator r.1 r.2) d) =
      fun r ↦ (d.factorial : ℝ) * (-1 : ℝ) ^ d *
        ∑ j : Fin n, (∑ i : Fin n, coxianAlpha n i * ((coxianSubgenerator r.1 r.2)⁻¹ ^ d) i j) *
          onesVec n j by funext r; rw [phMatrixMoment_def]; simp [dotProduct, Matrix.vecMul]]
    refine contDiffOn_const.mul (ContDiffOn.sum fun j _ ↦ ?_)
    exact (ContDiffOn.sum fun i _ ↦ contDiffOn_const.mul (hpow d i j)).mul contDiffOn_const
  rw [show (fun r : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦
      momentFitLoss w m (coxianAlpha n) (coxianSubgenerator r.1 r.2)) =
    fun r ↦ ∑ idx : Fin l, w idx *
      (phMatrixMoment (coxianAlpha n) (coxianSubgenerator r.1 r.2) (idx.val + 1) - m idx) ^ 2 from
    funext fun _ ↦ momentFitLoss_def _ _ _ _]
  exact ContDiffOn.sum fun idx _ ↦
    contDiffOn_const.mul (((hmom (idx.val + 1)).sub contDiffOn_const).pow 2)

/-- **Smoothness of the Unconstrained Coxian Loss**: `unconstrainedCoxianMomentLoss` is $C^k$
(including real-analytic $C^\omega$ and $C^\infty$) on `coxianParamDomain n`. -/
theorem contDiffOn_unconstrainedCoxianMomentLoss {n l : ℕ} (w m : Fin l → ℝ) (k : ℕ∞ω) :
    ContDiffOn ℝ k (fun q : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦
      unconstrainedCoxianMomentLoss w m q.1 q.2) (coxianParamDomain n) := by
  rw [show (fun q : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦ unconstrainedCoxianMomentLoss w m q.1 q.2) =
    (fun r : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦
      momentFitLoss w m (coxianAlpha n) (coxianSubgenerator r.1 r.2)) ∘ phiMap by funext q; simp]
  refine (contDiffOn_coxianMomentFitLoss w m k).comp (contDiff_phiMap k).contDiffOn ?_
  intro q hq j; simp only [phiMap_fst, phiLambda_apply]; exact pow_ne_zero 2 (hq j)

/-- **Differentiability of the Unconstrained Coxian Loss**: `unconstrainedCoxianMomentLoss` is
Fréchet differentiable on `coxianParamDomain n`. -/
theorem differentiableOn_unconstrainedCoxianMomentLoss {n l : ℕ} (w m : Fin l → ℝ) :
    DifferentiableOn ℝ (fun q : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦
      unconstrainedCoxianMomentLoss w m q.1 q.2) (coxianParamDomain n) :=
  fun q hq ↦ (contDiffOn_unconstrainedCoxianMomentLoss w m 1 q hq).differentiableWithinAt
    one_ne_zero

private lemma image_unconstrainedCoxianMomentLoss {n l : ℕ} (w m : Fin l → ℝ) :
    (fun q : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦
      unconstrainedCoxianMomentLoss w m q.1 q.2) '' coxianParamDomain n =
    (fun r : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦
      momentFitLoss w m (coxianAlpha n) (coxianSubgenerator r.1 r.2)) ''
      (phiMap '' coxianParamDomain n) := by
  rw [← image_comp]; exact image_congr fun _ _ ↦ by simp

/-- **Equivalence of Unconstrained and Extended Constrained Coxian Infima**: when `∀ k, 0 ≤ w k`,
minimizing `unconstrainedCoxianMomentLoss` over `coxianParamDomain n` has the exact same infimum as
minimizing `momentFitLoss` over `{r | IsExtendedCoxianParams r.1 r.2}`. -/
theorem sInf_unconstrainedCoxianMomentLoss_eq_extended {n l : ℕ} {w : Fin l → ℝ} (m : Fin l → ℝ)
    (hw : ∀ k, 0 ≤ w k) :
    sInf ((fun q : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦
        unconstrainedCoxianMomentLoss w m q.1 q.2) '' coxianParamDomain n) =
      sInf ((fun r : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦
        momentFitLoss w m (coxianAlpha n) (coxianSubgenerator r.1 r.2)) ''
          {r | IsExtendedCoxianParams r.1 r.2}) := by
  let f : (Fin n → ℝ) × (Fin (n - 1) → ℝ) → ℝ := fun r ↦
    momentFitLoss w m (coxianAlpha n) (coxianSubgenerator r.1 r.2)
  rw [image_unconstrainedCoxianMomentLoss]
  have hbdd_unc : BddBelow (f '' (phiMap '' coxianParamDomain n)) :=
    ⟨0, by rintro _ ⟨r, -, rfl⟩; exact momentFitLoss_nonneg hw _ _⟩
  have hbdd_ext : BddBelow (f '' {r | IsExtendedCoxianParams r.1 r.2}) :=
    ⟨0, by rintro _ ⟨r, -, rfl⟩; exact momentFitLoss_nonneg hw _ _⟩
  have hne_unc : (f '' (phiMap '' coxianParamDomain n)).Nonempty :=
    ((coxianParamDomain_nonempty n).image phiMap).image f
  have hsub : phiMap '' coxianParamDomain n ⊆ {r | IsExtendedCoxianParams r.1 r.2} := by
    rw [image_phiMap_coxianParamDomain]
    exact fun _ hr ↦ hr.isValidCoxianParams.isExtendedCoxianParams
  refine le_antisymm (le_csInf (hne_unc.mono (image_mono hsub)) ?_)
    (csInf_le_csInf hbdd_ext hne_unc (image_mono hsub))
  rintro _ ⟨r, hr, rfl⟩
  have hcont_at : ContinuousAt f r :=
    (contDiffOn_coxianMomentFitLoss w m 0).continuousOn.continuousAt
      ((isOpen_coxianParamDomain n).mem_nhds fun j ↦ (hr.1 j).ne')
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hr.mem_closure_image_phiMap
  exact ge_of_tendsto (hcont_at.tendsto.comp hseq_tend) (Eventually.of_forall fun k ↦
    csInf_le hbdd_unc ⟨seq k, hseq_mem k, rfl⟩)

/-- **Equivalence of Unconstrained and Constrained Coxian Infima**: when `∀ k, 0 ≤ w k`,
minimizing `unconstrainedCoxianMomentLoss` over `coxianParamDomain n` has the exact same infimum
as minimizing `momentFitLoss` over `{r | IsValidCoxianParams r.1 r.2}`. -/
theorem sInf_unconstrainedCoxianMomentLoss_eq_valid {n l : ℕ} {w : Fin l → ℝ} (m : Fin l → ℝ)
    (hw : ∀ k, 0 ≤ w k) :
    sInf ((fun q : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦
        unconstrainedCoxianMomentLoss w m q.1 q.2) '' coxianParamDomain n) =
      sInf ((fun r : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦
        momentFitLoss w m (coxianAlpha n) (coxianSubgenerator r.1 r.2)) ''
          {r | IsValidCoxianParams r.1 r.2}) := by
  let f : (Fin n → ℝ) × (Fin (n - 1) → ℝ) → ℝ := fun r ↦
    momentFitLoss w m (coxianAlpha n) (coxianSubgenerator r.1 r.2)
  have hbdd_val : BddBelow (f '' {r | IsValidCoxianParams r.1 r.2}) :=
    ⟨0, by rintro _ ⟨r, -, rfl⟩; exact momentFitLoss_nonneg hw _ _⟩
  have hbdd_ext : BddBelow (f '' {r | IsExtendedCoxianParams r.1 r.2}) :=
    ⟨0, by rintro _ ⟨r, -, rfl⟩; exact momentFitLoss_nonneg hw _ _⟩
  have hsub1 : phiMap '' coxianParamDomain n ⊆ {r | IsValidCoxianParams r.1 r.2} :=
    fun _ hr ↦ isValidCoxianParams_of_mem_image_phiMap hr
  have hsub2 : {r : (Fin n → ℝ) × (Fin (n - 1) → ℝ) | IsValidCoxianParams r.1 r.2} ⊆
      {r | IsExtendedCoxianParams r.1 r.2} := fun _ hr ↦ hr.isExtendedCoxianParams
  have hne_unc : (f '' (phiMap '' coxianParamDomain n)).Nonempty :=
    ((coxianParamDomain_nonempty n).image phiMap).image f
  have heq_ext := sInf_unconstrainedCoxianMomentLoss_eq_extended (n := n) m hw
  rw [image_unconstrainedCoxianMomentLoss] at heq_ext ⊢
  have hle_ext : sInf (f '' {r | IsExtendedCoxianParams r.1 r.2}) ≤
      sInf (f '' {r | IsValidCoxianParams r.1 r.2}) :=
    csInf_le_csInf hbdd_ext (hne_unc.mono (image_mono hsub1)) (image_mono hsub2)
  exact le_antisymm (heq_ext.trans_le hle_ext)
    (csInf_le_csInf hbdd_val hne_unc (image_mono hsub1))

end UnconstrainedReparametrization

end Papers.arxiv_2505_20379
