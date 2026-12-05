module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Axel Roques, Samuel Gruffaz, Kyurae Kim,
   Alain Oliviero-Durmus, Laurent Oudre, "Personalized Convolutional Dictionary Learning of
   Physiological Time Series", arXiv:2503.07687 (v1), https://arxiv.org/abs/2503.07687. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Papers.arxiv_2503_07687.Defs

import Mathlib.Tactic.Positivity

/-!
# PerCDL Model Reductions, Block-Coordinate Descent, and Federated OLS Aggregation

Model-level properties of CDL and PerCDL: PopCDL and IndCDL specializations of `perCdlObjective`,
scaling invariance and atom normalization, block-coordinate descent monotonicity for Algorithm 1,
and equivalence of Algorithm 2's federated PerCDU update with stacked ordinary least squares
(`PaperLib.Statistics.LinearModel.MultipleOLS`).

## Main declarations

- `Papers.«arxiv-2503.07687».perCdlObjective_popCDL_eq_cdlObjective`,
  `Papers.«arxiv-2503.07687».perCdlObjective_indCDL_eq`,
  `Papers.«arxiv-2503.07687».perCdlObjective_indCDL_indep`: PopCDL and IndCDL reductions.
- `Papers.«arxiv-2503.07687».linConv_smul_swap`, `Papers.«arxiv-2503.07687».linConv_smul_inv_smul`,
  `Papers.«arxiv-2503.07687».cdlObjective_scale_invariant`,
  `Papers.«arxiv-2503.07687».normalization_preserves_linConv`: scaling and normalization laws.
- `Papers.«arxiv-2503.07687».IsCscMinimizer`, `Papers.«arxiv-2503.07687».IsCduMinimizer`,
  `Papers.«arxiv-2503.07687».IsPerCscMinimizer`, `Papers.«arxiv-2503.07687».IsIpuMinimizer`,
  `Papers.«arxiv-2503.07687».IsPerCduMinimizer`,
  `Papers.«arxiv-2503.07687».cdl_init_step_nonincreasing`,
  `Papers.«arxiv-2503.07687».perCdl_step_nonincreasing`: block-coordinate descent (`alg:PerCDL`).
- `Papers.«arxiv-2503.07687».clientSigma`, `Papers.«arxiv-2503.07687».clientPhi`,
  `Papers.«arxiv-2503.07687».globalSigma`, `Papers.«arxiv-2503.07687».globalPhi`,
  `Papers.«arxiv-2503.07687».federatedPerCduUpdate`,
  `Papers.«arxiv-2503.07687».federatedPerCduUpdate_isMinOn`,
  `Papers.«arxiv-2503.07687».federatedCduUpdate_const_counts`: federated PerCDU sufficient
  statistics, stacked-OLS equivalence, unique minimization, and constant-count reduction.

## Source correspondence

From `{main,algorithm_paper,algorithm_federated_paper}.tex`
(`arXiv:2503.07687v1`): Sections 2.1–2.3, Appendix B (`\label{sec:federated}`), `alg:PerCDL`,
and `alg:Federated_learning`.
-/

public section

open ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2503_07687

/-! ### PopCDL/IndCDL Specializations and Scale Invariance -/

section SpecializationsAndScaleInvariance

/-- Setting `f(φ, a) = φ` reduces `perCdlObjective` to `cdlObjective` (PopCDL). -/
theorem perCdlObjective_popCDL_eq_cdlObjective {S K N L P M : ℕ} (lam : ℝ)
    (X : Fin S → EuclideanSpace ℝ (Fin N × Fin P))
    (Z : Fin S → Fin K → Fin (N - L + 1) → ℝ)
    (Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P)) (A : Fin S → Fin K → Fin M → ℝ) :
    perCdlObjective (fun φ (_ : Fin M → ℝ) ↦ φ) lam X Z Phi A =
      cdlObjective lam X Z Phi := by
  rw [perCdlObjective_def, cdlObjective_def]

/-- Setting `f(φ, a) = a` via `finProdFinEquiv` splits `perCdlObjective` into the sum of
single-subject CDL objectives (IndCDL). -/
theorem perCdlObjective_indCDL_eq {S K N L P : ℕ} (lam : ℝ)
    (X : Fin S → EuclideanSpace ℝ (Fin N × Fin P))
    (Z : Fin S → Fin K → Fin (N - L + 1) → ℝ)
    (Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P)) (A : Fin S → Fin K → Fin (L * P) → ℝ) :
    perCdlObjective
        (fun (_ : EuclideanSpace ℝ (Fin L × Fin P)) (a : Fin (L * P) → ℝ) ↦
          WithLp.toLp 2 fun lp : Fin L × Fin P ↦ a (finProdFinEquiv lp))
        lam X Z Phi A =
      ∑ s : Fin S, cdlObjective lam (fun _ : Fin 1 ↦ X s) (fun _ : Fin 1 ↦ Z s)
        (fun k ↦ WithLp.toLp 2 fun lp : Fin L × Fin P ↦ A s k (finProdFinEquiv lp)) := by
  rw [perCdlObjective_def]
  simp_rw [cdlObjective_def, Fintype.sum_unique, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Under the IndCDL transformation `f(φ, a) = a`, `perCdlObjective` is independent of `Phi`. -/
theorem perCdlObjective_indCDL_indep {S K N L P : ℕ} (lam : ℝ)
    (X : Fin S → EuclideanSpace ℝ (Fin N × Fin P))
    (Z : Fin S → Fin K → Fin (N - L + 1) → ℝ)
    (Phi₁ Phi₂ : Fin K → EuclideanSpace ℝ (Fin L × Fin P))
    (A : Fin S → Fin K → Fin (L * P) → ℝ) :
    perCdlObjective
        (fun (_ : EuclideanSpace ℝ (Fin L × Fin P)) (a : Fin (L * P) → ℝ) ↦
          WithLp.toLp 2 fun lp : Fin L × Fin P ↦ a (finProdFinEquiv lp))
        lam X Z Phi₁ A =
      perCdlObjective
        (fun (_ : EuclideanSpace ℝ (Fin L × Fin P)) (a : Fin (L * P) → ℝ) ↦
          WithLp.toLp 2 fun lp : Fin L × Fin P ↦ a (finProdFinEquiv lp))
        lam X Z Phi₂ A := by
  rw [perCdlObjective_indCDL_eq, perCdlObjective_indCDL_eq]

/-- Scalar multiplication commutes between the activation and atom arguments of `linConv`. -/
theorem linConv_smul_swap {N L P : ℕ} (c : ℝ) (z : Fin (N - L + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin L × Fin P)) :
    linConv (c • z) y = linConv z (c • y) := by
  rw [linConv_smul_left, linConv_smul_right]

/-- Scaling activations by `c ≠ 0` and the atom by `c⁻¹` leaves `linConv` invariant. -/
theorem linConv_smul_inv_smul {N L P : ℕ} {c : ℝ} (hc : c ≠ 0) (z : Fin (N - L + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin L × Fin P)) :
    linConv (c • z) (c⁻¹ • y) = linConv z y := by
  rw [linConv_smul_swap, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Scaling activations by strictly positive weights preserves nonnegativity. -/
theorem isNonnegActivations_smul_iff {S K M : ℕ} {c : Fin K → ℝ} (hc : ∀ k, 0 < c k)
    (Z : Fin S → Fin K → Fin M → ℝ) :
    IsNonnegActivations (fun s k ↦ c k • Z s k) ↔ IsNonnegActivations Z := by
  simp only [isNonnegActivations_iff, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun h s k t ↦ nonneg_of_mul_nonneg_right (h s k t) (hc k),
    fun h s k t ↦ mul_nonneg (hc k).le (h s k t)⟩

/-- The CDL objective is invariant under nonzero per-atom rescaling `Z s k ↦ c k • Z s k`,
`Phi k ↦ (c k)⁻¹ • Phi k`. -/
theorem cdlObjective_scale_invariant {S K N L P : ℕ} (lam : ℝ)
    (X : Fin S → EuclideanSpace ℝ (Fin N × Fin P))
    (Z : Fin S → Fin K → Fin (N - L + 1) → ℝ)
    (Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P)) {c : Fin K → ℝ} (hc : ∀ k, c k ≠ 0) :
    cdlObjective lam X (fun s k ↦ c k • Z s k) (fun k ↦ (c k)⁻¹ • Phi k) =
      cdlObjective lam X Z Phi := by
  simp only [cdlObjective_def]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hconv : (∑ k : Fin K, linConv (c k • Z s k) ((c k)⁻¹ • Phi k)) =
        ∑ k : Fin K, linConv (Z s k) (Phi k) :=
      Finset.sum_congr rfl fun k _ ↦ linConv_smul_inv_smul (hc k) (Z s k) (Phi k)
    rw [hconv]
  · congr 1
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [l0Norm_smul_of_ne_zero (hc k)]

/-- Atom normalization (`c = ‖φ‖`) yields a unit-norm atom and preserves `linConv` when the
activation is scaled by `c`. -/
theorem normalization_preserves_linConv {N L P : ℕ} (z : Fin (N - L + 1) → ℝ)
    {φ : EuclideanSpace ℝ (Fin L × Fin P)} (hφ : φ ≠ 0) :
    let c : ℝ := ‖φ‖
    ‖c⁻¹ • φ‖ = 1 ∧ linConv (c • z) (c⁻¹ • φ) = linConv z φ := by
  intro c
  have hc : c ≠ 0 := norm_ne_zero_iff.mpr hφ
  refine ⟨?_, linConv_smul_inv_smul hc z φ⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc]

/-- Dictionary normalization preserves `IsUnitNormDictionary` and `cdlObjective` when each
atom `Phi k` is nonzero. -/
theorem normalization_preserves_cdlObjective {S K N L P : ℕ} (lam : ℝ)
    (X : Fin S → EuclideanSpace ℝ (Fin N × Fin P))
    (Z : Fin S → Fin K → Fin (N - L + 1) → ℝ)
    {Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P)} (hPhi : ∀ k, Phi k ≠ 0) :
    let Phi' : Fin K → EuclideanSpace ℝ (Fin L × Fin P) := fun k ↦ ‖Phi k‖⁻¹ • Phi k
    let Z' : Fin S → Fin K → Fin (N - L + 1) → ℝ := fun s k ↦ ‖Phi k‖ • Z s k
    IsUnitNormDictionary Phi' ∧ cdlObjective lam X Z' Phi' = cdlObjective lam X Z Phi := by
  intro Phi' Z'
  have hc : ∀ k, ‖Phi k‖ ≠ 0 := fun k ↦ norm_ne_zero_iff.mpr (hPhi k)
  refine ⟨isUnitNormDictionary_iff.mpr fun k ↦ ?_,
    cdlObjective_scale_invariant lam X Z Phi hc⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hc k)]

end SpecializationsAndScaleInvariance

/-! ### Block-Coordinate Descent for Algorithm 1 (`alg:PerCDL`) -/

section BlockCoordinateDescent

section CdlSteps

variable {S K N L P : ℕ}

/-- Optimality predicate for the CDL convolutional sparse coding (CSC) step. -/
def IsCscMinimizer (lam : ℝ) (X : Fin S → EuclideanSpace ℝ (Fin N × Fin P))
    (Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P))
    (Z : Fin S → Fin K → Fin (N - L + 1) → ℝ) : Prop :=
  IsNonnegActivations Z ∧
    IsMinOn (fun Z' ↦ cdlObjective lam X Z' Phi) {Z' | IsNonnegActivations Z'} Z

@[simp]
lemma isCscMinimizer_iff {lam : ℝ} {X : Fin S → EuclideanSpace ℝ (Fin N × Fin P)}
    {Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P)}
    {Z : Fin S → Fin K → Fin (N - L + 1) → ℝ} :
    IsCscMinimizer lam X Phi Z ↔ IsNonnegActivations Z ∧
      IsMinOn (fun Z' ↦ cdlObjective lam X Z' Phi) {Z' | IsNonnegActivations Z'} Z := by rfl

/-- Optimality predicate for the CDL convolutional dictionary update (CDU) step. -/
def IsCduMinimizer (X : Fin S → EuclideanSpace ℝ (Fin N × Fin P))
    (Z : Fin S → Fin K → Fin (N - L + 1) → ℝ)
    (Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P)) : Prop :=
  IsUnitNormDictionary Phi ∧
    IsMinOn (fun Phi' ↦ ∑ s : Fin S, ‖X s - ∑ k : Fin K, linConv (Z s k) (Phi' k)‖ ^ 2)
      {Phi' | IsUnitNormDictionary Phi'} Phi

@[simp]
lemma isCduMinimizer_iff {X : Fin S → EuclideanSpace ℝ (Fin N × Fin P)}
    {Z : Fin S → Fin K → Fin (N - L + 1) → ℝ}
    {Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P)} :
    IsCduMinimizer X Z Phi ↔ IsUnitNormDictionary Phi ∧
      IsMinOn (fun Phi' ↦ ∑ s : Fin S, ‖X s - ∑ k : Fin K, linConv (Z s k) (Phi' k)‖ ^ 2)
        {Phi' | IsUnitNormDictionary Phi'} Phi := by rfl

lemma isCduMinimizer_iff_isMinOn_cdlObjective (lam : ℝ)
    {X : Fin S → EuclideanSpace ℝ (Fin N × Fin P)}
    {Z : Fin S → Fin K → Fin (N - L + 1) → ℝ}
    {Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P)} :
    IsCduMinimizer X Z Phi ↔ IsUnitNormDictionary Phi ∧
      IsMinOn (fun Phi' ↦ cdlObjective lam X Z Phi')
        {Phi' | IsUnitNormDictionary Phi'} Phi := by
  simp only [isCduMinimizer_iff, isMinOn_iff, cdlObjective_def, add_le_add_iff_right]

/-- One CSC followed by CDU iteration in Algorithm 1 preserves feasibility, maintains
nonnegativity of `cdlObjective` (when `0 ≤ lam`), and does not increase `cdlObjective`. -/
theorem cdl_init_step_nonincreasing {lam : ℝ} (hlam : 0 ≤ lam)
    {X : Fin S → EuclideanSpace ℝ (Fin N × Fin P)}
    {Z Z' : Fin S → Fin K → Fin (N - L + 1) → ℝ}
    {Phi Phi' : Fin K → EuclideanSpace ℝ (Fin L × Fin P)}
    (hZ : IsNonnegActivations Z) (hPhi : IsUnitNormDictionary Phi)
    (hCSC : IsCscMinimizer lam X Phi Z') (hCDU : IsCduMinimizer X Z' Phi') :
    IsNonnegActivations Z' ∧ IsUnitNormDictionary Phi' ∧
      0 ≤ cdlObjective lam X Z' Phi' ∧ cdlObjective lam X Z' Phi' ≤ cdlObjective lam X Z Phi := by
  have h1 : cdlObjective lam X Z' Phi ≤ cdlObjective lam X Z Phi := hCSC.2 hZ
  have hCDU' := (isCduMinimizer_iff_isMinOn_cdlObjective lam).mp hCDU
  have h2 : cdlObjective lam X Z' Phi' ≤ cdlObjective lam X Z' Phi := hCDU'.2 hPhi
  exact ⟨hCSC.1, hCDU.1, cdlObjective_nonneg hlam X Z' Phi', h2.trans h1⟩

end CdlSteps

section PerCdlSteps

variable {S K N L P M : ℕ}

/-- Optimality predicate for the PerCDL convolutional sparse coding (CSC) step. -/
def IsPerCscMinimizer
    (f : EuclideanSpace ℝ (Fin L × Fin P) → (Fin M → ℝ) → EuclideanSpace ℝ (Fin L × Fin P))
    (lam : ℝ) (X : Fin S → EuclideanSpace ℝ (Fin N × Fin P))
    (Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P))
    (A : Fin S → Fin K → Fin M → ℝ) (Z : Fin S → Fin K → Fin (N - L + 1) → ℝ) : Prop :=
  IsNonnegActivations Z ∧
    IsMinOn (fun Z' ↦ perCdlObjective f lam X Z' Phi A) {Z' | IsNonnegActivations Z'} Z

@[simp]
lemma isPerCscMinimizer_iff
    {f : EuclideanSpace ℝ (Fin L × Fin P) → (Fin M → ℝ) → EuclideanSpace ℝ (Fin L × Fin P)}
    {lam : ℝ} {X : Fin S → EuclideanSpace ℝ (Fin N × Fin P)}
    {Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P)}
    {A : Fin S → Fin K → Fin M → ℝ} {Z : Fin S → Fin K → Fin (N - L + 1) → ℝ} :
    IsPerCscMinimizer f lam X Phi A Z ↔ IsNonnegActivations Z ∧
      IsMinOn (fun Z' ↦ perCdlObjective f lam X Z' Phi A)
        {Z' | IsNonnegActivations Z'} Z := by rfl

/-- Optimality predicate for the PerCDL individual parameters update (IPU) step over a feasible
set `SA`. -/
def IsIpuMinimizer
    (f : EuclideanSpace ℝ (Fin L × Fin P) → (Fin M → ℝ) → EuclideanSpace ℝ (Fin L × Fin P))
    (SA : Set (Fin S → Fin K → Fin M → ℝ))
    (X : Fin S → EuclideanSpace ℝ (Fin N × Fin P)) (Z : Fin S → Fin K → Fin (N - L + 1) → ℝ)
    (Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P)) (A : Fin S → Fin K → Fin M → ℝ) : Prop :=
  A ∈ SA ∧ IsMinOn
    (fun A' ↦ ∑ s : Fin S, ‖X s - ∑ k : Fin K, linConv (Z s k) (f (Phi k) (A' s k))‖ ^ 2)
    SA A

@[simp]
lemma isIpuMinimizer_iff
    {f : EuclideanSpace ℝ (Fin L × Fin P) → (Fin M → ℝ) → EuclideanSpace ℝ (Fin L × Fin P)}
    {SA : Set (Fin S → Fin K → Fin M → ℝ)}
    {X : Fin S → EuclideanSpace ℝ (Fin N × Fin P)} {Z : Fin S → Fin K → Fin (N - L + 1) → ℝ}
    {Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P)} {A : Fin S → Fin K → Fin M → ℝ} :
    IsIpuMinimizer f SA X Z Phi A ↔ A ∈ SA ∧ IsMinOn
      (fun A' ↦ ∑ s : Fin S, ‖X s - ∑ k : Fin K, linConv (Z s k) (f (Phi k) (A' s k))‖ ^ 2)
      SA A := by rfl

lemma isIpuMinimizer_iff_isMinOn_perCdlObjective
    (f : EuclideanSpace ℝ (Fin L × Fin P) → (Fin M → ℝ) → EuclideanSpace ℝ (Fin L × Fin P))
    (lam : ℝ) {SA : Set (Fin S → Fin K → Fin M → ℝ)}
    {X : Fin S → EuclideanSpace ℝ (Fin N × Fin P)} {Z : Fin S → Fin K → Fin (N - L + 1) → ℝ}
    {Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P)} {A : Fin S → Fin K → Fin M → ℝ} :
    IsIpuMinimizer f SA X Z Phi A ↔
      A ∈ SA ∧ IsMinOn (fun A' ↦ perCdlObjective f lam X Z Phi A') SA A := by
  simp only [isIpuMinimizer_iff, isMinOn_iff, perCdlObjective_def, add_le_add_iff_right]

/-- Optimality predicate for the PerCDL personalized dictionary update (PerCDU) step. -/
def IsPerCduMinimizer
    (f : EuclideanSpace ℝ (Fin L × Fin P) → (Fin M → ℝ) → EuclideanSpace ℝ (Fin L × Fin P))
    (X : Fin S → EuclideanSpace ℝ (Fin N × Fin P)) (Z : Fin S → Fin K → Fin (N - L + 1) → ℝ)
    (A : Fin S → Fin K → Fin M → ℝ) (Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P)) : Prop :=
  IsUnitNormDictionary Phi ∧ IsMinOn
    (fun Phi' ↦ ∑ s : Fin S, ‖X s - ∑ k : Fin K, linConv (Z s k) (f (Phi' k) (A s k))‖ ^ 2)
    {Phi' | IsUnitNormDictionary Phi'} Phi

@[simp]
lemma isPerCduMinimizer_iff
    {f : EuclideanSpace ℝ (Fin L × Fin P) → (Fin M → ℝ) → EuclideanSpace ℝ (Fin L × Fin P)}
    {X : Fin S → EuclideanSpace ℝ (Fin N × Fin P)} {Z : Fin S → Fin K → Fin (N - L + 1) → ℝ}
    {A : Fin S → Fin K → Fin M → ℝ} {Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P)} :
    IsPerCduMinimizer f X Z A Phi ↔ IsUnitNormDictionary Phi ∧ IsMinOn
      (fun Phi' ↦ ∑ s : Fin S, ‖X s - ∑ k : Fin K, linConv (Z s k) (f (Phi' k) (A s k))‖ ^ 2)
      {Phi' | IsUnitNormDictionary Phi'} Phi := by rfl

lemma isPerCduMinimizer_iff_isMinOn_perCdlObjective
    (f : EuclideanSpace ℝ (Fin L × Fin P) → (Fin M → ℝ) → EuclideanSpace ℝ (Fin L × Fin P))
    (lam : ℝ) {X : Fin S → EuclideanSpace ℝ (Fin N × Fin P)}
    {Z : Fin S → Fin K → Fin (N - L + 1) → ℝ}
    {A : Fin S → Fin K → Fin M → ℝ} {Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P)} :
    IsPerCduMinimizer f X Z A Phi ↔
      IsUnitNormDictionary Phi ∧
        IsMinOn (fun Phi' ↦ perCdlObjective f lam X Z Phi' A)
          {Phi' | IsUnitNormDictionary Phi'} Phi := by
  simp only [isPerCduMinimizer_iff, isMinOn_iff, perCdlObjective_def, add_le_add_iff_right]

/-- One IPU, CSC, and PerCDU iteration in Algorithm 1 preserves feasibility, maintains
nonnegativity of `perCdlObjective` (when `0 ≤ lam`), and does not increase
`perCdlObjective`. -/
theorem perCdl_step_nonincreasing
    {f : EuclideanSpace ℝ (Fin L × Fin P) → (Fin M → ℝ) → EuclideanSpace ℝ (Fin L × Fin P)}
    {SA : Set (Fin S → Fin K → Fin M → ℝ)} {lam : ℝ} (hlam : 0 ≤ lam)
    {X : Fin S → EuclideanSpace ℝ (Fin N × Fin P)}
    {Z Z' : Fin S → Fin K → Fin (N - L + 1) → ℝ}
    {Phi Phi' : Fin K → EuclideanSpace ℝ (Fin L × Fin P)}
    {A A' : Fin S → Fin K → Fin M → ℝ}
    (hZ : IsNonnegActivations Z) (hPhi : IsUnitNormDictionary Phi) (hA : A ∈ SA)
    (hIPU : IsIpuMinimizer f SA X Z Phi A') (hCSC : IsPerCscMinimizer f lam X Phi A' Z')
    (hPerCDU : IsPerCduMinimizer f X Z' A' Phi') :
    A' ∈ SA ∧ IsNonnegActivations Z' ∧ IsUnitNormDictionary Phi' ∧
      0 ≤ perCdlObjective f lam X Z' Phi' A' ∧
      perCdlObjective f lam X Z' Phi' A' ≤ perCdlObjective f lam X Z Phi A := by
  have hIPU' := (isIpuMinimizer_iff_isMinOn_perCdlObjective f lam).mp hIPU
  have hPerCDU' := (isPerCduMinimizer_iff_isMinOn_perCdlObjective f lam).mp hPerCDU
  have h1 : perCdlObjective f lam X Z Phi A' ≤ perCdlObjective f lam X Z Phi A := hIPU'.2 hA
  have h2 : perCdlObjective f lam X Z' Phi A' ≤ perCdlObjective f lam X Z Phi A' := hCSC.2 hZ
  have h3 : perCdlObjective f lam X Z' Phi' A' ≤ perCdlObjective f lam X Z' Phi A' :=
    hPerCDU'.2 hPhi
  exact ⟨hIPU.1, hCSC.1, hPerCDU.1, perCdlObjective_nonneg f hlam X Z' Phi' A',
    (h3.trans h2).trans h1⟩

end PerCdlSteps

end BlockCoordinateDescent

/-! ### Federated PerCDU Sufficient Statistics and OLS Equivalence (`alg:Federated_learning`) -/

section FederatedPerCDU

/-- Stacked design matrix across all subjects `s ∈ [1, S]` and observations `j ∈ [1, p s]`. -/
def stackedDesignMatrix {Θ ι : Type*} (S : ℕ) (p : ℕ → ℕ)
    (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) :
    Matrix ((Σ s : ↥(Finset.Icc 1 S), ↥(Finset.Icc 1 (p s))) × ι) ι ℝ :=
  Matrix.of fun ⟨⟨s, _⟩, i⟩ j ↦ LOp (a s.1) i j

lemma stackedDesignMatrix_def {Θ ι : Type*} (S : ℕ) (p : ℕ → ℕ)
    (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) :
    stackedDesignMatrix S p LOp a = Matrix.of fun ⟨⟨s, _⟩, i⟩ j ↦ LOp (a s.1) i j := by rfl

@[simp]
lemma stackedDesignMatrix_apply {Θ ι : Type*} (S : ℕ) (p : ℕ → ℕ)
    (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ)
    (sj : Σ s : ↥(Finset.Icc 1 S), ↥(Finset.Icc 1 (p s))) (i j : ι) :
    stackedDesignMatrix S p LOp a (sj, i) j = LOp (a sj.1.1) i j := by rfl

/-- Stacked observation vector corresponding to `stackedDesignMatrix`. -/
def stackedResponse {ι : Type*} (S : ℕ) (p : ℕ → ℕ)
    (y : ℕ → ℕ → EuclideanSpace ℝ ι) :
    (Σ s : ↥(Finset.Icc 1 S), ↥(Finset.Icc 1 (p s))) × ι → ℝ :=
  fun ⟨⟨s, j⟩, i⟩ ↦ y s.1 j.1 i

lemma stackedResponse_def {ι : Type*} (S : ℕ) (p : ℕ → ℕ)
    (y : ℕ → ℕ → EuclideanSpace ℝ ι) :
    stackedResponse S p y = fun ⟨⟨s, j⟩, i⟩ ↦ y s.1 j.1 i := by rfl

@[simp]
lemma stackedResponse_apply {ι : Type*} (S : ℕ) (p : ℕ → ℕ)
    (y : ℕ → ℕ → EuclideanSpace ℝ ι)
    (sj : Σ s : ↥(Finset.Icc 1 S), ↥(Finset.Icc 1 (p s))) (i : ι) :
    stackedResponse S p y (sj, i) = y sj.1.1 sj.2.1 i := by rfl

section SufficientStatistics

variable {Θ ι : Type*} [Fintype ι]

/-- Client sufficient statistic $\tilde{\Sigma}_s = p_s \mathcal{L}(a_s)^\top \mathcal{L}(a_s)$. -/
def clientSigma (p : ℕ → ℕ) (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) (s : ℕ) :
    Matrix ι ι ℝ :=
  (p s : ℝ) • gramAt LOp (a s)

lemma clientSigma_def (p : ℕ → ℕ) (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) (s : ℕ) :
    clientSigma p LOp a s = (p s : ℝ) • gramAt LOp (a s) := by rfl

@[simp]
lemma clientSigma_apply (p : ℕ → ℕ) (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) (s : ℕ) (i j : ι) :
    clientSigma p LOp a s i j = (p s : ℝ) * gramAt LOp (a s) i j := by rfl

/-- Client sufficient statistic
$\tilde{\phi}_s = \sum_{j=1}^{p_s} \mathcal{L}(a_s)^\top y_s[j]$. -/
noncomputable def clientPhi [DecidableEq ι] (p : ℕ → ℕ) (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ)
    (y : ℕ → ℕ → EuclideanSpace ℝ ι) (s : ℕ) : EuclideanSpace ℝ ι :=
  ∑ j ∈ Finset.Icc 1 (p s), (LOp (a s))ᵀ.toEuclideanLin (y s j)

lemma clientPhi_def [DecidableEq ι] (p : ℕ → ℕ) (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ)
    (y : ℕ → ℕ → EuclideanSpace ℝ ι) (s : ℕ) :
    clientPhi p LOp a y s =
      ∑ j ∈ Finset.Icc 1 (p s), (LOp (a s))ᵀ.toEuclideanLin (y s j) := by rfl

/-- Global aggregated Gram matrix
$\tilde{\Sigma} = \sum_{s=1}^S p_s \mathcal{L}(a_s)^\top \mathcal{L}(a_s)$. -/
def globalSigma (S : ℕ) (p : ℕ → ℕ) (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) : Matrix ι ι ℝ :=
  ∑ s ∈ Finset.Icc 1 S, clientSigma p LOp a s

lemma globalSigma_def (S : ℕ) (p : ℕ → ℕ) (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) :
    globalSigma S p LOp a = ∑ s ∈ Finset.Icc 1 S, clientSigma p LOp a s := by rfl

@[simp]
lemma globalSigma_apply (S : ℕ) (p : ℕ → ℕ) (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) (i j : ι) :
    globalSigma S p LOp a i j = ∑ s ∈ Finset.Icc 1 S, clientSigma p LOp a s i j := by
  rw [globalSigma_def, Matrix.sum_apply]

/-- Global aggregated right-hand side
$\sum_{s=1}^S \sum_{j=1}^{p_s} \mathcal{L}(a_s)^\top y_s[j]$. -/
noncomputable def globalPhi [DecidableEq ι] (S : ℕ) (p : ℕ → ℕ) (LOp : Θ → Matrix ι ι ℝ)
    (a : ℕ → Θ) (y : ℕ → ℕ → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∑ s ∈ Finset.Icc 1 S, clientPhi p LOp a y s

lemma globalPhi_def [DecidableEq ι] (S : ℕ) (p : ℕ → ℕ) (LOp : Θ → Matrix ι ι ℝ)
    (a : ℕ → Θ) (y : ℕ → ℕ → EuclideanSpace ℝ ι) :
    globalPhi S p LOp a y = ∑ s ∈ Finset.Icc 1 S, clientPhi p LOp a y s := by rfl

/-- Federated PerCDU closed-form update $\tilde{\Sigma}^{-1} \sum_{s=1}^S \tilde{\phi}_s$
(prior to unit-norm normalization). -/
noncomputable def federatedPerCduUpdate [DecidableEq ι] (S : ℕ) (p : ℕ → ℕ)
    (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) (y : ℕ → ℕ → EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (globalSigma S p LOp a)⁻¹.toEuclideanLin (globalPhi S p LOp a y)

lemma federatedPerCduUpdate_def [DecidableEq ι] (S : ℕ) (p : ℕ → ℕ)
    (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) (y : ℕ → ℕ → EuclideanSpace ℝ ι) :
    federatedPerCduUpdate S p LOp a y =
      (globalSigma S p LOp a)⁻¹.toEuclideanLin (globalPhi S p LOp a y) := by rfl

private lemma toEuclideanLin_ofLp [DecidableEq ι] (A : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := by
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]

private lemma toEuclideanLin_apply [DecidableEq ι] (A : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    A.toEuclideanLin x i = ∑ j : ι, A i j * x j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_one [DecidableEq ι] (x : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  ext i
  simp

private lemma card_Icc_one (n : ℕ) : (Finset.Icc 1 n).card = n := by
  simp [Nat.card_Icc]

/-- The aggregated Gram matrix `globalSigma` equals `ProbabilityTheory.gramMatrix` of the stacked
design matrix `stackedDesignMatrix`. -/
theorem globalSigma_eq_gramMatrix (S : ℕ) (p : ℕ → ℕ) (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) :
    globalSigma S p LOp a = ProbabilityTheory.gramMatrix (stackedDesignMatrix S p LOp a) := by
  ext j k
  rw [globalSigma_apply, ← Finset.sum_coe_sort (Finset.Icc 1 S),
    ProbabilityTheory.gramMatrix_apply, Fintype.sum_prod_type, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [clientSigma_apply, gramAt_apply, stackedDesignMatrix_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, card_Icc_one, nsmul_eq_mul]

lemma globalSigma_isSymm (S : ℕ) (p : ℕ → ℕ) (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) :
    (globalSigma S p LOp a).IsSymm := by
  rw [globalSigma_eq_gramMatrix]
  exact ProbabilityTheory.gramMatrix_isSymm _

lemma globalSigma_posSemidef (S : ℕ) (p : ℕ → ℕ) (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) :
    (globalSigma S p LOp a).PosSemidef := by
  rw [globalSigma_eq_gramMatrix]
  exact ProbabilityTheory.gramMatrix_posSemidef _

/-- The aggregated vector `globalPhi` equals the transpose-design product `Xᵀ *ᵥ y_stack`. -/
theorem globalPhi_eq_transpose_mulVec [DecidableEq ι] (S : ℕ) (p : ℕ → ℕ)
    (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) (y : ℕ → ℕ → EuclideanSpace ℝ ι) :
    (globalPhi S p LOp a y).ofLp =
      (stackedDesignMatrix S p LOp a)ᵀ *ᵥ stackedResponse S p y := by
  ext k
  have hsum : ∀ (F : Finset ℕ) (g : ℕ → EuclideanSpace ℝ ι),
      (∑ s ∈ F, g s).ofLp k = ∑ s ∈ F, (g s).ofLp k := fun F g ↦ by
    induction F using Finset.cons_induction with
    | empty => simp
    | cons _ _ _ _ => simp
  rw [globalPhi_def, hsum, ← Finset.sum_coe_sort (Finset.Icc 1 S), Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [clientPhi_def, hsum, ← Finset.sum_coe_sort (Finset.Icc 1 (p s.1))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show ((LOp (a s.1))ᵀ.toEuclideanLin (y s.1 j.1)).ofLp k =
      (LOp (a s.1))ᵀ.toEuclideanLin (y s.1 j.1) k from rfl, toEuclideanLin_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- The federated PerCDU closed-form update coincides with `ProbabilityTheory.multipleOlsEstimate`
on the stacked design matrix and response vector. -/
theorem federatedPerCduUpdate_eq_multipleOlsEstimate [DecidableEq ι] (S : ℕ) (p : ℕ → ℕ)
    (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) (y : ℕ → ℕ → EuclideanSpace ℝ ι) :
    (federatedPerCduUpdate S p LOp a y).ofLp =
      ProbabilityTheory.multipleOlsEstimate
        (stackedDesignMatrix S p LOp a) (stackedResponse S p y) := by
  rw [federatedPerCduUpdate_def, toEuclideanLin_ofLp, globalSigma_eq_gramMatrix,
    globalPhi_eq_transpose_mulVec, ProbabilityTheory.multipleOlsEstimate_def]

/-- The federated PerCDU sum-of-squares objective equals `ProbabilityTheory.olsObjective` on the
stacked regression problem. -/
theorem federatedPerCduObjective_eq_olsObjective [DecidableEq ι] (S : ℕ) (p : ℕ → ℕ)
    (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) (y : ℕ → ℕ → EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ ι) :
    (∑ s ∈ Finset.Icc 1 S, ∑ j ∈ Finset.Icc 1 (p s),
        ‖y s j - (LOp (a s)).toEuclideanLin φ‖ ^ 2) =
      ProbabilityTheory.olsObjective
        (stackedDesignMatrix S p LOp a) (stackedResponse S p y) φ.ofLp := by
  rw [← Finset.sum_coe_sort (Finset.Icc 1 S), ProbabilityTheory.olsObjective_def,
    Fintype.sum_prod_type, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_coe_sort (Finset.Icc 1 (p s.1))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, stackedResponse_apply]
  have hmul : (stackedDesignMatrix S p LOp a *ᵥ φ.ofLp) (⟨s, j⟩, i) =
      (LOp (a s.1)).toEuclideanLin φ i := by
    rw [Matrix.mulVec, dotProduct, toEuclideanLin_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  rw [hmul]

/-- Under invertible global Gram determinant, `federatedPerCduUpdate` is the unique global
minimizer of the PerCDU least-squares objective over `Set.univ`. -/
theorem federatedPerCduUpdate_isMinOn_of_isUnit [DecidableEq ι] (S : ℕ) (p : ℕ → ℕ)
    (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) (y : ℕ → ℕ → EuclideanSpace ℝ ι)
    (hdet : IsUnit (globalSigma S p LOp a).det) (φ : EuclideanSpace ℝ ι) :
    IsMinOn
        (fun ψ ↦ ∑ s ∈ Finset.Icc 1 S, ∑ j ∈ Finset.Icc 1 (p s),
          ‖y s j - (LOp (a s)).toEuclideanLin ψ‖ ^ 2)
        Set.univ φ ↔
      φ = federatedPerCduUpdate S p LOp a y := by
  have hdet' : IsUnit (ProbabilityTheory.gramMatrix (stackedDesignMatrix S p LOp a)).det := by
    rwa [← globalSigma_eq_gramMatrix]
  have heq : (fun ψ : EuclideanSpace ℝ ι ↦
      ∑ s ∈ Finset.Icc 1 S, ∑ j ∈ Finset.Icc 1 (p s),
        ‖y s j - (LOp (a s)).toEuclideanLin ψ‖ ^ 2) =
      fun ψ ↦ ProbabilityTheory.olsObjective
        (stackedDesignMatrix S p LOp a) (stackedResponse S p y) ψ.ofLp := by
    ext ψ
    exact federatedPerCduObjective_eq_olsObjective S p LOp a y ψ
  rw [heq]
  have hmin :
      IsMinOn
          (fun ψ : EuclideanSpace ℝ ι ↦ ProbabilityTheory.olsObjective
            (stackedDesignMatrix S p LOp a) (stackedResponse S p y) ψ.ofLp)
          Set.univ φ ↔
        IsMinOn
          (ProbabilityTheory.olsObjective
            (stackedDesignMatrix S p LOp a) (stackedResponse S p y))
          Set.univ φ.ofLp := by
    simp only [isMinOn_iff, Set.mem_univ, forall_true_left]
    refine ⟨fun h v ↦ h (WithLp.toLp 2 v), fun h ψ ↦ h ψ.ofLp⟩
  rw [hmin, ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hdet',
    ← federatedPerCduUpdate_eq_multipleOlsEstimate]
  exact ⟨fun h ↦ by ext i; exact congrFun h i, fun h ↦ congrArg WithLp.ofLp h⟩

/-- Under positive definiteness of `globalSigma`, `federatedPerCduUpdate` uniquely minimizes the
PerCDU least-squares objective over `Set.univ`. -/
theorem federatedPerCduUpdate_isMinOn [DecidableEq ι] (S : ℕ) (p : ℕ → ℕ)
    (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) (y : ℕ → ℕ → EuclideanSpace ℝ ι)
    (hSigma : (globalSigma S p LOp a).PosDef) (φ : EuclideanSpace ℝ ι) :
    IsMinOn
        (fun ψ ↦ ∑ s ∈ Finset.Icc 1 S, ∑ j ∈ Finset.Icc 1 (p s),
          ‖y s j - (LOp (a s)).toEuclideanLin ψ‖ ^ 2)
        Set.univ φ ↔
      φ = federatedPerCduUpdate S p LOp a y :=
  federatedPerCduUpdate_isMinOn_of_isUnit S p LOp a y
    (isUnit_iff_ne_zero.mpr hSigma.det_pos.ne') φ

/-- For `LOp = fun _ ↦ 1` and constant positive observation counts `p s = p₀` (`0 < p₀`, `0 < S`),
`federatedPerCduUpdate` reduces to the unweighted global average of client averages. -/
theorem federatedCduUpdate_const_counts [DecidableEq ι] (S p₀ : ℕ) (hS : 0 < S) (hp₀ : 0 < p₀)
    (p : ℕ → ℕ) (hp : ∀ s ∈ Finset.Icc 1 S, p s = p₀) (a : ℕ → Θ)
    (y : ℕ → ℕ → EuclideanSpace ℝ ι) :
    federatedPerCduUpdate S p (fun _ ↦ (1 : Matrix ι ι ℝ)) a y =
      (S : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 S, (p₀ : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 p₀, y s j := by
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hp₀_ne : (p₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp₀.ne'
  have hSigma :
      globalSigma S p (fun _ ↦ (1 : Matrix ι ι ℝ)) a =
        ((S : ℝ) * (p₀ : ℝ)) • (1 : Matrix ι ι ℝ) := by
    rw [globalSigma_def]
    have hsum :
        (∑ s ∈ Finset.Icc 1 S, clientSigma p (fun _ ↦ (1 : Matrix ι ι ℝ)) a s) =
          ∑ _ ∈ Finset.Icc 1 S, (p₀ : ℝ) • (1 : Matrix ι ι ℝ) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [clientSigma_def, hp s hs, gramAt_def, Matrix.transpose_one, Matrix.mul_one]
    rw [hsum, Finset.sum_const, card_Icc_one, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hSigma_inv :
      (globalSigma S p (fun _ ↦ (1 : Matrix ι ι ℝ)) a)⁻¹ =
        ((S : ℝ) * (p₀ : ℝ))⁻¹ • (1 : Matrix ι ι ℝ) := by
    rw [hSigma]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ (mul_ne_zero hS_ne hp₀_ne), one_smul]
  have hPhi :
      globalPhi S p (fun _ ↦ (1 : Matrix ι ι ℝ)) a y =
        ∑ s ∈ Finset.Icc 1 S, ∑ j ∈ Finset.Icc 1 p₀, y s j := by
    rw [globalPhi_def]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [clientPhi_def, hp s hs]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.transpose_one, toEuclideanLin_one]
  rw [federatedPerCduUpdate_def, hSigma_inv, hPhi, map_smul, LinearMap.smul_apply,
    toEuclideanLin_one, mul_inv_rev, mul_comm (p₀ : ℝ)⁻¹, ← smul_smul, Finset.smul_sum]

end SufficientStatistics

end FederatedPerCDU

end Papers.arxiv_2503_07687
