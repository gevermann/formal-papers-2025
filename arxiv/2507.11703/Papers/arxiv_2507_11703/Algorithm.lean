module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatiana Tatarenko, Angelia Nedić, "Fast
   Distributed Nash Equilibrium Seeking in Monotone Games", arXiv:2507.11703,
   https://arxiv.org/abs/2507.11703. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11703.GameSetup
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FinCases

/-!
# Accelerated Direct Method, Lipschitz & Projection Lemmas, Decomposition, and Proposition 1

This module formalizes Section 3 and Section 4 (up to `\label{prop:3points}`) of Tatiana Tatarenko
and Angelia Nedić, *"Fast Distributed Nash Equilibrium Seeking in Monotone Games"*
(`arXiv:2507.11703`, `automatica.tex`), under standard Lean axioms.

## Main declarations

- **Augmented carriers**: `diagVec`, `augActionSet`, `hilbertProjection_augActionSet_apply`,
  `hilbertProjection_augActionSet_diag`, `hilbertProjection_augActionSet_offdiag`,
  `consensusLift`, `augPseudoGradient`, `inner_augPseudoGradient_diag_eq`,
  `inner_augPseudoGradient_consensusLift_eq`, `inner_augPseudoGradient_consensusLift_sub_eq`.
- **Algorithm 1**: `admSeq`, `admHat`, `admSeq_zero`, `admSeq_one`, `admSeq_succ`, `admHat_def`,
  `admHat_apply`, `admSeq_mem_augActionSet_of_two_le`, `admSeq_diag_eq`, `admSeq_offdiag_eq`,
  `admHat_row_eq`.
- **Lipschitz and three-point lemmas**: `norm_augPseudoGradient_sub_le`,
  `norm_augPseudoGradient_sub_le_univ`, `three_point_projection_le`.
- **Consensus–disagreement decomposition**: `consensusMat`, `disagreementMat`, `consensusRowVec`,
  `consensusMat_add_disagreementMat`, `consensusMat_eq_consensusLift`, `consensusMat_consensusLift`,
  `disagreementMat_consensusLift`, `inner_consensusMat_disagreementMat`,
  `inner_consensusMat_sub_disagreementMat`, `norm_sub_consensusLift_sq_eq`,
  `consensusMat_mul_mixing`, `mixing_mul_consensusLift`, `norm_mul_disagreementMat_le`,
  `norm_mul_sub_consensusLift_sq_le`, `norm_one_sub_mul_sub_consensusLift_sq_le`.
- **Proposition 1, mismatch generalization, and Erratum 3**: `prop_3points`,
  `prop_3points_with_mismatch`, and `erratum3_prop_3points_false`.

## Source correspondence

Anchored to `automatica.tex` (lines 452–712):

- `\label{eq:est}`, `\label{eq:ext_gm}`: `diagVec`, `augActionSet`, `consensusLift`,
  `augPseudoGradient`.
- Algorithm 1 and `\label{eq:compactAlg}`: `admSeq`, `admHat`, `admSeq_diag_eq`,
  `admSeq_offdiag_eq`, `admHat_row_eq`.
- `\label{lem:Lip}`: `norm_augPseudoGradient_sub_le`, `norm_augPseudoGradient_sub_le_univ`.
- `\label{lem:3p}`: `three_point_projection_le`.
- `\label{eq-perp-dec}`: `consensusMat`, `disagreementMat`, `consensusRowVec`,
  `inner_consensusMat_disagreementMat`, `norm_sub_consensusLift_sq_eq`,
  `norm_mul_sub_consensusLift_sq_le`.
- `\label{prop:3points}`: `prop_3points`, `prop_3points_with_mismatch`,
  `erratum3_prop_3points_false`.

## Mathematical remarks

`IsLipschitzGame` (Assumption 3) only assumes coordinatewise Lipschitz continuity of
`partialDeriv J i` with respect to `x i ∈ Ω i`, while Algorithm 1 evaluates `augPseudoGradient J`
at mixed iterates `admHat ... k = W * admSeq ... k`, whose diagonal entries need not belong to `Ω i`
when off-diagonal estimates lie outside `Ω i`. Consequently, Lemma 1 only yields Lipschitz
continuity on `augActionSet Ω` (`norm_augPseudoGradient_sub_le`), and Proposition 1 can fail under
`IsLipschitzGame` alone even for strongly monotone globally `C¹` convex games; see
`erratum3_prop_3points_false`. Requiring global coordinatewise Lipschitz continuity
(`IsGlobalLipschitzGame`) yields both `norm_augPseudoGradient_sub_le_univ` and `prop_3points`, while
`prop_3points_with_mismatch` further avoids exact telescoping.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2507_11703

/-! ### 1. Augmented Carriers and Pseudo-Gradient Estimation -/

section AugmentedCarriers

/-- Squared Frobenius norm of an `n × n` real matrix as a double sum of squared entries. -/
theorem frobenius_norm_sq_eq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    ‖X‖ ^ 2 = ∑ i, ∑ j, X i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two]

/-- Diagonal vector `diag(X)` of an `n × n` matrix viewed in `EuclideanSpace ℝ (Fin n)`. -/
def diagVec {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Matrix.diag X)

/-- Definitional equality for `diagVec`. -/
theorem diagVec_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    diagVec X = WithLp.toLp 2 (Matrix.diag X) := rfl

@[simp, grind =]
theorem diagVec_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    diagVec X i = X i i := rfl

@[simp]
theorem diagVec_zero {n : ℕ} : diagVec (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by ext i; simp

theorem diagVec_add {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    diagVec (X + Y) = diagVec X + diagVec Y := by ext i; simp

theorem diagVec_sub {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    diagVec (X - Y) = diagVec X - diagVec Y := by ext i; simp

theorem diagVec_smul {n : ℕ} (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    diagVec (c • X) = c • diagVec X := by ext i; simp

theorem norm_diagVec_le {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ‖diagVec X‖ ≤ ‖X‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, frobenius_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [diagVec_apply, Real.norm_eq_abs, sq_abs] using
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (X i j)) (Finset.mem_univ i)

/-- Augmented action set `Ω_a = {X ∈ ℝ^{n × n} | ∀ i, X i i ∈ Ω i}`. -/
def augActionSet {n : ℕ} (Ω : Fin n → Set ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | ∀ i, X i i ∈ Ω i}

/-- Definitional equality for `augActionSet`. -/
theorem augActionSet_def {n : ℕ} (Ω : Fin n → Set ℝ) :
    augActionSet Ω = {X | ∀ i, X i i ∈ Ω i} := rfl

@[simp, grind =]
theorem mem_augActionSet_iff {n : ℕ} {Ω : Fin n → Set ℝ} {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ augActionSet Ω ↔ ∀ i, X i i ∈ Ω i := Iff.rfl

theorem nonempty_augActionSet {n : ℕ} {Ω : Fin n → Set ℝ} (hne : ∀ i, (Ω i).Nonempty) :
    (augActionSet Ω).Nonempty :=
  ⟨Matrix.diagonal fun i ↦ (hne i).some, fun i ↦ by
    simpa only [mem_augActionSet_iff, Matrix.diagonal_apply_eq] using (hne i).some_mem⟩

theorem convex_augActionSet {n : ℕ} {Ω : Fin n → Set ℝ} (hconv : ∀ i, Convex ℝ (Ω i)) :
    Convex ℝ (augActionSet Ω) := fun _ hX _ hY _ _ ha hb hab i ↦ by
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
    hconv i (hX i) (hY i) ha hb hab

/-- Convexity predicate using the `[InnerProductSpace ℝ E]` module instances. -/
abbrev InnerConvex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Y : Set E) : Prop := Convex ℝ Y

private abbrev innerAdd {E : Type*} [NormedAddCommGroup E] : Add E :=
  inferInstance
private abbrev innerSMul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] : SMul ℝ E :=
  inferInstance

private lemma inner_add_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X Y B : E) : inner ℝ ((innerAdd (E := E)).add X Y) B = inner ℝ X B + inner ℝ Y B :=
  inner_add_left X Y B

private lemma inner_smul_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℝ) (X B : E) : inner ℝ ((innerSMul (E := E)).smul a X) B = a * inner ℝ X B :=
  real_inner_smul_left X B a

private lemma frob_smul_eq {n : ℕ} (a : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    (innerSMul (E := Matrix (Fin n) (Fin n) ℝ)).smul a X = a • X := by
  refine ext_inner_right ℝ fun B ↦ ?_
  rw [inner_smul_apply, Matrix.frobenius_inner_smul_left, conj_trivial]

private lemma frob_add_eq {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    (innerAdd (E := Matrix (Fin n) (Fin n) ℝ)).add X Y = X + Y := by
  refine ext_inner_right ℝ fun B ↦ ?_
  rw [inner_add_apply]
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib]

/-- Transport `Convex ℝ Y` from the global `Matrix` module instances to the Frobenius
`InnerProductSpace` module instances expected by `GameTheory.hilbertProjection`. -/
theorem convex_matrix_frobenius {n : ℕ} {Y : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hconv : Convex ℝ Y) : InnerConvex Y := by
  intro x hx y hy a b ha hb hab
  change (innerAdd (E := Matrix (Fin n) (Fin n) ℝ)).add
      ((innerSMul (E := Matrix (Fin n) (Fin n) ℝ)).smul a x)
      ((innerSMul (E := Matrix (Fin n) (Fin n) ℝ)).smul b y) ∈ Y
  rw [frob_add_eq, frob_smul_eq, frob_smul_eq]
  exact hconv hx hy ha hb hab

theorem isClosed_augActionSet {n : ℕ} {Ω : Fin n → Set ℝ} (hclosed : ∀ i, IsClosed (Ω i)) :
    IsClosed (augActionSet Ω) := by
  have heq : augActionSet Ω =
      ⋂ i : Fin n, (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X i i) ⁻¹' Ω i := by
    ext X; simp only [mem_augActionSet_iff, Set.mem_iInter, Set.mem_preimage]
  rw [heq]; refine isClosed_iInter fun i ↦ (hclosed i).preimage ?_
  have hlip : LipschitzWith 1 (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X i i) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro X Y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact Matrix.norm_apply_le_frobenius_norm (X - Y) i i
  exact hlip.continuous

theorem isComplete_augActionSet {n : ℕ} {Ω : Fin n → Set ℝ} (hclosed : ∀ i, IsClosed (Ω i)) :
    IsComplete (augActionSet Ω) := (isClosed_augActionSet hclosed).isComplete

/-- Entrywise characterization of the Hilbert projection onto `augActionSet Ω`: diagonal entries
project onto each `Ω i`, while off-diagonal entries remain unchanged. -/
theorem hilbertProjection_augActionSet_apply {n : ℕ} {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    GameTheory.hilbertProjection (augActionSet Ω) (nonempty_augActionSet hne)
      (isComplete_augActionSet hclosed) (convex_matrix_frobenius (convex_augActionSet hconv))
      X i j =
      if i = j then
        GameTheory.hilbertProjection (Ω i) (hne i) (hclosed i).isComplete (hconv i) (X i i)
      else X i j := by
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦ if a = b then
    GameTheory.hilbertProjection (Ω a) (hne a) (hclosed a).isComplete (hconv a) (X a a) else X a b
  have hQ : Q = GameTheory.hilbertProjection (augActionSet Ω) (nonempty_augActionSet hne)
      (isComplete_augActionSet hclosed) (convex_matrix_frobenius (convex_augActionSet hconv))
      X := by
    refine (GameTheory.eq_hilbertProjection_iff (nonempty_augActionSet hne)
      (isComplete_augActionSet hclosed)
      (convex_matrix_frobenius (convex_augActionSet hconv))).mpr ⟨fun a ↦ ?_, fun Y hY ↦ ?_⟩
    · simpa only [Q, Matrix.of_apply, ↓reduceIte] using
        GameTheory.hilbertProjection_mem (Ω a) (hne a) (hclosed a).isComplete (hconv a) (X a a)
    · rw [Matrix.frobenius_real_inner_eq_sum_mul]
      refine Finset.sum_nonpos fun a _ ↦ Finset.sum_nonpos fun b _ ↦ ?_
      by_cases hab : a = b
      · subst hab
        simpa only [Q, Matrix.sub_apply, Matrix.of_apply, ↓reduceIte, RCLike.inner_apply,
          conj_trivial, mul_comm (Y a a - _)] using
          GameTheory.inner_hilbertProjection_le_zero (hne a) (hclosed a).isComplete (hconv a)
            (X a a) (hY a)
      · simp [Q, hab]
  exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hQ.symm

@[simp]
theorem hilbertProjection_augActionSet_diag {n : ℕ} {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (X : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    GameTheory.hilbertProjection (augActionSet Ω) (nonempty_augActionSet hne)
      (isComplete_augActionSet hclosed) (convex_matrix_frobenius (convex_augActionSet hconv))
      X i i =
      GameTheory.hilbertProjection (Ω i) (hne i) (hclosed i).isComplete (hconv i) (X i i) := by
  simp [hilbertProjection_augActionSet_apply hne hclosed hconv]

theorem hilbertProjection_augActionSet_offdiag {n : ℕ} {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (X : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j) :
    GameTheory.hilbertProjection (augActionSet Ω) (nonempty_augActionSet hne)
      (isComplete_augActionSet hclosed) (convex_matrix_frobenius (convex_augActionSet hconv))
      X i j = X i j := by
  simp [hilbertProjection_augActionSet_apply hne hclosed hconv, hij]

/-- Consensus lift `consensusLift x` placing `xᵀ` into every row of an `n × n` matrix. -/
def consensusLift {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ j ↦ x j

/-- Definitional equality for `consensusLift`. -/
theorem consensusLift_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    consensusLift x = Matrix.of fun _ j ↦ x j := rfl

@[simp, grind =]
theorem consensusLift_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    consensusLift x i j = x j := rfl

@[simp] theorem diagVec_consensusLift {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    diagVec (consensusLift x) = x := by ext i; simp

theorem mem_augActionSet_consensusLift_iff {n : ℕ} {Ω : Fin n → Set ℝ}
    {x : EuclideanSpace ℝ (Fin n)} : consensusLift x ∈ augActionSet Ω ↔ x ∈ jointSet Ω := by
  simp [mem_augActionSet_iff, mem_jointSet_iff]

@[simp] theorem consensusLift_zero {n : ℕ} :
    consensusLift (0 : EuclideanSpace ℝ (Fin n)) = 0 := by ext i j; simp

theorem consensusLift_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    consensusLift (x + y) = consensusLift x + consensusLift y := by ext i j; simp

theorem consensusLift_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    consensusLift (x - y) = consensusLift x - consensusLift y := by ext i j; simp

theorem consensusLift_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    consensusLift (c • x) = c • consensusLift x := by ext i j; simp

theorem norm_consensusLift_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖consensusLift x‖ ^ 2 = (n : ℝ) * ‖x‖ ^ 2 := by
  rw [frobenius_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [consensusLift_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

theorem norm_consensusLift_sub_sq {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ‖consensusLift x - consensusLift y‖ ^ 2 = (n : ℝ) * ‖x - y‖ ^ 2 := by
  rw [← consensusLift_sub, norm_consensusLift_sq]

/-- Augmented pseudo-gradient matrix `F_a(X) = Diag(∇₁ J₁(X₀), …, ∇ₙ Jₙ(X_{n-1}))`. -/
noncomputable def augPseudoGradient {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ partialDeriv J i (X i)

/-- Definitional equality for `augPseudoGradient`. -/
theorem augPseudoGradient_def {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    augPseudoGradient J X = Matrix.diagonal fun i ↦ partialDeriv J i (X i) := rfl

@[simp, grind =]
theorem augPseudoGradient_apply {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    augPseudoGradient J X i j = if i = j then partialDeriv J i (X i) else 0 := by
  simp [augPseudoGradient_def, Matrix.diagonal_apply]

theorem augPseudoGradient_apply_diag {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    augPseudoGradient J X i i = partialDeriv J i (X i) := by simp

theorem augPseudoGradient_apply_ne {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j) :
    augPseudoGradient J X i j = 0 := by simp [hij]

theorem augPseudoGradient_consensusLift {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    augPseudoGradient J (consensusLift x) = Matrix.diagonal fun i ↦ pseudoGradient J x i := by
  ext i j; by_cases hij : i = j
  · subst hij; simp only [augPseudoGradient_apply_diag, Matrix.diagonal_apply_eq,
      pseudoGradient_apply]; rfl
  · simp [hij]

theorem inner_augPseudoGradient_diag_eq {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    inner ℝ (augPseudoGradient J X) Y = ∑ i, partialDeriv J i (X i) * Y i i := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [augPseudoGradient_apply_diag]
  · intro j _ hij; rw [augPseudoGradient_apply_ne J X hij.symm, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem inner_augPseudoGradient_consensusLift_eq {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (Y : Matrix (Fin n) (Fin n) ℝ) :
    inner ℝ (augPseudoGradient J (consensusLift x)) Y =
      inner ℝ (pseudoGradient J x) (diagVec Y) := by
  rw [inner_augPseudoGradient_diag_eq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, pseudoGradient_apply, diagVec_apply, mul_comm]; rfl

theorem inner_augPseudoGradient_consensusLift_sub_eq {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (Y : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (augPseudoGradient J (consensusLift x)) (Y - consensusLift y) =
      inner ℝ (pseudoGradient J x) (diagVec Y - y) := by
  rw [inner_augPseudoGradient_consensusLift_eq, diagVec_sub, diagVec_consensusLift]

theorem inner_augPseudoGradient_sub_consensusLift_eq {n : ℕ} (J : Fin n → (Fin n → ℝ) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (augPseudoGradient J (consensusLift x) - augPseudoGradient J (consensusLift y))
        (Z - consensusLift w) =
      inner ℝ (pseudoGradient J x - pseudoGradient J y) (diagVec Z - w) := by
  rw [inner_sub_left, inner_augPseudoGradient_consensusLift_sub_eq,
    inner_augPseudoGradient_consensusLift_sub_eq, inner_sub_left]

end AugmentedCarriers

/-! ### 2. Algorithm 1 (Accelerated Direct Method) -/

section Algorithm1

/-- Iterate sequence `{X^k}` of the Accelerated Direct Method (ADM) in compact matrix form
`\label{eq:compactAlg}`: `X^0 = X₀`, `X^1 = W * X₀`, and for `k ≥ 1`,
`X^{k+1} = P_{Ω_a}(W * X^k - α_k (F_a(W * X^k) + λ_k (F_a(X^k) - F_a(W * X^{k-1}))))`. -/
noncomputable def admSeq {n : ℕ} (Ω : Fin n → Set ℝ)
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℕ → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => X₀
  | 1 => W * X₀
  | k + 2 =>
    let Xk := admSeq Ω hne hclosed hconv J W α lam X₀ k
    let Xk1 := admSeq Ω hne hclosed hconv J W α lam X₀ (k + 1)
    let Hk := W * Xk
    let Hk1 := W * Xk1
    GameTheory.hilbertProjection (augActionSet Ω) (nonempty_augActionSet hne)
      (isComplete_augActionSet hclosed) (convex_matrix_frobenius (convex_augActionSet hconv))
      (Hk1 - α (k + 1) • (augPseudoGradient J Hk1 +
        lam (k + 1) • (augPseudoGradient J Xk1 - augPseudoGradient J Hk)))

/-- Mixed communication iterate `X̂^k = W * X^k` of the Accelerated Direct Method. -/
noncomputable def admHat {n : ℕ} (Ω : Fin n → Set ℝ)
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℕ → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  W * admSeq Ω hne hclosed hconv J W α lam X₀ k

theorem admSeq_zero {n : ℕ} (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i)) (J : Fin n → (Fin n → ℝ) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℕ → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ) :
    admSeq Ω hne hclosed hconv J W α lam X₀ 0 = X₀ := rfl

theorem admSeq_one {n : ℕ} (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i)) (J : Fin n → (Fin n → ℝ) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℕ → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ) :
    admSeq Ω hne hclosed hconv J W α lam X₀ 1 = W * X₀ := rfl

theorem admHat_def {n : ℕ} (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i)) (J : Fin n → (Fin n → ℝ) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℕ → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    admHat Ω hne hclosed hconv J W α lam X₀ k =
      W * admSeq Ω hne hclosed hconv J W α lam X₀ k := rfl

@[simp, grind =]
theorem admHat_apply {n : ℕ} (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i)) (J : Fin n → (Fin n → ℝ) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℕ → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (i ℓ : Fin n) :
    admHat Ω hne hclosed hconv J W α lam X₀ k i ℓ =
      (W * admSeq Ω hne hclosed hconv J W α lam X₀ k) i ℓ := rfl

theorem admSeq_one_eq_admHat_zero {n : ℕ} (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i)) (J : Fin n → (Fin n → ℝ) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℕ → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ) :
    admSeq Ω hne hclosed hconv J W α lam X₀ 1 =
      admHat Ω hne hclosed hconv J W α lam X₀ 0 := rfl

theorem admSeq_succ {n : ℕ} (Ω : Fin n → Set ℝ)
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℕ → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : 1 ≤ k) :
    admSeq Ω hne hclosed hconv J W α lam X₀ (k + 1) =
      GameTheory.hilbertProjection (augActionSet Ω) (nonempty_augActionSet hne)
        (isComplete_augActionSet hclosed) (convex_matrix_frobenius (convex_augActionSet hconv))
        (admHat Ω hne hclosed hconv J W α lam X₀ k -
          α k • (augPseudoGradient J (admHat Ω hne hclosed hconv J W α lam X₀ k) +
            lam k • (augPseudoGradient J (admSeq Ω hne hclosed hconv J W α lam X₀ k) -
              augPseudoGradient J (admHat Ω hne hclosed hconv J W α lam X₀ (k - 1))))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

theorem admSeq_mem_augActionSet_of_two_le {n : ℕ} (Ω : Fin n → Set ℝ)
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℕ → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : 2 ≤ k) :
    admSeq Ω hne hclosed hconv J W α lam X₀ k ∈ augActionSet Ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa only [admSeq] using GameTheory.hilbertProjection_mem (augActionSet Ω)
    (nonempty_augActionSet hne) (isComplete_augActionSet hclosed)
    (convex_matrix_frobenius (convex_augActionSet hconv)) _

/-- Coordinatewise consensus mixing formula `admHat ... k i ℓ = ∑ j, W i j * admSeq ... k j ℓ`. -/
theorem admHat_row_eq {n : ℕ} (Ω : Fin n → Set ℝ)
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℕ → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (i ℓ : Fin n) :
    admHat Ω hne hclosed hconv J W α lam X₀ k i ℓ =
      ∑ j, W i j * admSeq Ω hne hclosed hconv J W α lam X₀ k j ℓ :=
  Matrix.mul_apply

/-- Diagonal player-action update matching the coordinatewise projected gradient step of ADM. -/
theorem admSeq_diag_eq {n : ℕ} (Ω : Fin n → Set ℝ)
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℕ → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : 1 ≤ k) (i : Fin n) :
    admSeq Ω hne hclosed hconv J W α lam X₀ (k + 1) i i =
      GameTheory.hilbertProjection (Ω i) (hne i) (hclosed i).isComplete (hconv i)
        (admHat Ω hne hclosed hconv J W α lam X₀ k i i -
          α k * (partialDeriv J i (admHat Ω hne hclosed hconv J W α lam X₀ k i) +
            lam k * (partialDeriv J i (admSeq Ω hne hclosed hconv J W α lam X₀ k i) -
              partialDeriv J i (admHat Ω hne hclosed hconv J W α lam X₀ (k - 1) i)))) := by
  rw [admSeq_succ Ω hne hclosed hconv J W α lam X₀ hk,
    hilbertProjection_augActionSet_diag hne hclosed hconv]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    augPseudoGradient_apply_diag]

/-- Off-diagonal estimate update setting `admSeq ... (k + 1) i ℓ = admHat ... k i ℓ` for
`i ≠ ℓ`. -/
theorem admSeq_offdiag_eq {n : ℕ} (Ω : Fin n → Set ℝ)
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (α lam : ℕ → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : 1 ≤ k)
    {i ℓ : Fin n} (hiℓ : i ≠ ℓ) :
    admSeq Ω hne hclosed hconv J W α lam X₀ (k + 1) i ℓ =
      admHat Ω hne hclosed hconv J W α lam X₀ k i ℓ := by
  rw [admSeq_succ Ω hne hclosed hconv J W α lam X₀ hk,
    hilbertProjection_augActionSet_offdiag hne hclosed hconv _ hiℓ]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    augPseudoGradient_apply_ne _ _ hiℓ, sub_self, mul_zero, add_zero, sub_zero]

end Algorithm1

/-! ### 3. Lipschitz (`lem:Lip`) and Three-Point Projection (`lem:3p`) Lemmas -/

section LipschitzAndThreePoint

/-- **Augmented pseudo-gradient Lipschitz bound (`\label{lem:Lip}`)**: under
`IsLipschitzGame Ω J L_own L_other`, `augPseudoGradient J` is Lipschitz continuous on
`augActionSet Ω` with constant `lipConst L_own L_other = maxᵢ √(L_ownᵢ² + L_otherᵢ²)`. -/
theorem norm_augPseudoGradient_sub_le {n : ℕ} {Ω : Fin n → Set ℝ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_own L_other : Fin n → ℝ} (hlip : IsLipschitzGame Ω J L_own L_other)
    {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ augActionSet Ω) (hY : Y ∈ augActionSet Ω) :
    ‖augPseudoGradient J X - augPseudoGradient J Y‖ ≤ lipConst L_own L_other * ‖X - Y‖ := by
  have hsq : ‖augPseudoGradient J X - augPseudoGradient J Y‖ ^ 2 ≤
      (lipConst L_own L_other * ‖X - Y‖) ^ 2 := by
    have hdiff : augPseudoGradient J X - augPseudoGradient J Y =
        Matrix.diagonal fun i ↦ partialDeriv J i (X i) - partialDeriv J i (Y i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiff, Matrix.frobenius_norm_diagonal, EuclideanSpace.real_norm_sq_eq, mul_pow,
      frobenius_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hisq := pow_le_pow_left₀ (abs_nonneg _) (abs_partialDeriv_sub_le hlip i (hX i) (hY i)) 2
    rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq] at hisq
    have hconst : Real.sqrt (L_own i ^ 2 + L_other i ^ 2) ^ 2 ≤ lipConst L_own L_other ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_sq_add_sq_le_lipConst L_own L_other i) 2
    rw [Real.sq_sqrt (by positivity)] at hconst
    calc (WithLp.toLp 2 (fun i ↦ partialDeriv J i (X i) - partialDeriv J i (Y i)) i) ^ 2
        = |partialDeriv J i (X i) - partialDeriv J i (Y i)| ^ 2 := (sq_abs _).symm
      _ ≤ (L_own i ^ 2 + L_other i ^ 2) * ∑ j, (WithLp.toLp 2 (X i - Y i) j) ^ 2 := hisq
      _ ≤ lipConst L_own L_other ^ 2 * ∑ j, (WithLp.toLp 2 (X i - Y i) j) ^ 2 :=
          mul_le_mul_of_nonneg_right hconst (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = lipConst L_own L_other ^ 2 * ∑ j, (X i j - Y i j) ^ 2 := rfl
  exact le_of_sq_le_sq hsq (mul_nonneg (lipConst_nonneg L_own L_other) (norm_nonneg _))

/-- Global Lipschitz bound for `augPseudoGradient J` on all of `Matrix (Fin n) (Fin n) ℝ` under
`IsGlobalLipschitzGame J L_own L_other`. -/
theorem norm_augPseudoGradient_sub_le_univ {n : ℕ} {J : Fin n → (Fin n → ℝ) → ℝ}
    {L_own L_other : Fin n → ℝ} (hlip : IsGlobalLipschitzGame J L_own L_other)
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    ‖augPseudoGradient J X - augPseudoGradient J Y‖ ≤ lipConst L_own L_other * ‖X - Y‖ :=
  norm_augPseudoGradient_sub_le (hlip.isLipschitzGame (fun _ ↦ Set.univ))
    (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)

/-- **Three-point projection inequality (`\label{lem:3p}`)**: Hilbert metric projection bound for
`y = P_Y(z - α • g)` onto a nonempty closed convex set `Y ⊆ ℝ^{n × n}`. -/
theorem three_point_projection_le {n : ℕ} {Y : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hne : Y.Nonempty) (hclosed : IsClosed Y) (hconv : Convex ℝ Y)
    (z g : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) {x : Matrix (Fin n) (Fin n) ℝ} (hx : x ∈ Y) :
    let y := GameTheory.hilbertProjection Y hne hclosed.isComplete
      (convex_matrix_frobenius hconv) (z - α • g)
    α * inner ℝ g (y - x) + (1 / 2) * ‖z - y‖ ^ 2 ≤
      (1 / 2) * ‖x - z‖ ^ 2 - (1 / 2) * ‖x - y‖ ^ 2 := by
  intro y
  have hobt : inner ℝ (z - α • g - y) (x - y) ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hclosed.isComplete
      (convex_matrix_frobenius hconv) (z - α • g) hx
  have h1 : inner ℝ (z - y) (y - x) - α * inner ℝ g (y - x) ≥ 0 := by
    have hrew : z - α • g - y = (z - y) - α • g := by abel
    have hxy : x - y = -(y - x) := by abel
    rw [hrew, hxy, inner_neg_right, inner_sub_left, Matrix.frobenius_inner_smul_left,
      conj_trivial, neg_nonpos] at hobt
    exact hobt
  have hthree : ‖x - z‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * inner ℝ (z - y) (y - x) + ‖z - y‖ ^ 2 := by
    rw [show x - z = (x - y) - (z - y) by abel, norm_sub_sq_real]
    have hsym : inner ℝ (x - y) (z - y) = -inner ℝ (z - y) (y - x) := by
      rw [real_inner_comm, show x - y = -(y - x) by abel, inner_neg_right]
    linarith
  linarith

end LipschitzAndThreePoint

/-! ### 4. Orthogonal Consensus–Disagreement Decomposition (`\label{eq-perp-dec}`) -/

section ConsensusDecomposition

/-- Consensus projection matrix `X_∥ = completeConsensus * X` averaging the rows of `X`. -/
noncomputable def consensusMat {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.completeConsensus (Fin n) * X

/-- Definitional equality for `consensusMat`. -/
theorem consensusMat_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    consensusMat X = Matrix.completeConsensus (Fin n) * X := rfl

@[simp, grind =]
theorem consensusMat_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    consensusMat X i j = (n : ℝ)⁻¹ * ∑ r, X r j := by
  simp only [consensusMat_def, Matrix.mul_apply, Matrix.completeConsensus_apply,
    Fintype.card_fin, ← Finset.mul_sum]

/-- Disagreement matrix `X_⊥ = X - X_∥`. -/
noncomputable def disagreementMat {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := X - consensusMat X

/-- Definitional equality for `disagreementMat`. -/
theorem disagreementMat_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    disagreementMat X = X - consensusMat X := rfl

@[simp, grind =]
theorem disagreementMat_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    disagreementMat X i j = X i j - consensusMat X i j := rfl

/-- Average row vector `x_∥ = (1/n) ∑ᵢ Xᵢ` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def consensusRowVec {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ (n : ℝ)⁻¹ * ∑ i, X i j

/-- Definitional equality for `consensusRowVec`. -/
theorem consensusRowVec_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    consensusRowVec X = WithLp.toLp 2 fun j ↦ (n : ℝ)⁻¹ * ∑ i, X i j := rfl

@[simp, grind =]
theorem consensusRowVec_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    consensusRowVec X j = (n : ℝ)⁻¹ * ∑ i, X i j := rfl

theorem consensusMat_add_disagreementMat {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    consensusMat X + disagreementMat X = X := by rw [disagreementMat_def, add_sub_cancel]

theorem consensusMat_eq_consensusLift {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    consensusMat X = consensusLift (consensusRowVec X) := by ext i j; simp

@[simp] theorem diagVec_consensusMat {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    diagVec (consensusMat X) = consensusRowVec X := by
  rw [consensusMat_eq_consensusLift, diagVec_consensusLift]

@[simp] theorem consensusMat_consensusLift {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    consensusMat (consensusLift x) = consensusLift x := by
  ext i j; rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 i
  · have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [consensusMat_apply, consensusLift_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; field_simp [hnpos]

@[simp] theorem disagreementMat_consensusLift {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    disagreementMat (consensusLift x) = 0 := by
  rw [disagreementMat_def, consensusMat_consensusLift, sub_self]

@[simp] theorem consensusRowVec_consensusLift {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    consensusRowVec (consensusLift x) = x := by
  ext j; rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 j
  · have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [consensusRowVec_apply, consensusLift_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; field_simp [hnpos]

theorem norm_consensusMat_sub_consensusLift_sq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖consensusMat X - consensusLift z‖ ^ 2 = (n : ℝ) * ‖consensusRowVec X - z‖ ^ 2 := by
  rw [consensusMat_eq_consensusLift, norm_consensusLift_sub_sq]

theorem col_sum_disagreementMat_eq_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    ∑ i, disagreementMat X i j = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [disagreementMat_apply, consensusMat_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hnpos]; ring

theorem inner_consensusLift_disagreementMat {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    (Y : Matrix (Fin n) (Fin n) ℝ) :
    inner ℝ (consensusLift z) (disagreementMat Y) = 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  calc ∑ i, consensusLift z i j * disagreementMat Y i j
      = z j * ∑ i, disagreementMat Y i j := by simp only [consensusLift_apply, Finset.mul_sum]
    _ = 0 := by rw [col_sum_disagreementMat_eq_zero, mul_zero]

/-- Frobenius orthogonality between the consensus and disagreement components `⟪X_∥, X_⊥⟫ = 0`. -/
theorem inner_consensusMat_disagreementMat {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    inner ℝ (consensusMat X) (disagreementMat X) = 0 := by
  rw [consensusMat_eq_consensusLift]
  exact inner_consensusLift_disagreementMat (consensusRowVec X) X

theorem inner_consensusMat_sub_disagreementMat {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (consensusMat X - consensusLift z) (disagreementMat X) = 0 := by
  rw [consensusMat_eq_consensusLift, ← consensusLift_sub]
  exact inner_consensusLift_disagreementMat (consensusRowVec X - z) X

/-- Pythagorean decomposition
`‖X - consensusLift z‖² = ‖consensusMat X - consensusLift z‖² + ‖disagreementMat X‖²`. -/
theorem norm_sub_consensusLift_sq_eq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖X - consensusLift z‖ ^ 2 =
      ‖consensusMat X - consensusLift z‖ ^ 2 + ‖disagreementMat X‖ ^ 2 := by
  have hsplit : X - consensusLift z = (consensusMat X - consensusLift z) + disagreementMat X := by
    conv_lhs => rw [← consensusMat_add_disagreementMat X]
    abel
  rw [hsplit, norm_add_sq_real, inner_consensusMat_sub_disagreementMat, mul_zero, add_zero]

theorem consensusMat_mul_mixing {n : ℕ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix G W) (X : Matrix (Fin n) (Fin n) ℝ) :
    consensusMat (W * X) = consensusMat X := by
  rw [consensusMat_def, consensusMat_def, ← Matrix.mul_assoc]; congr 1; ext i j
  simp only [Matrix.mul_apply, Matrix.completeConsensus_apply, Fintype.card_fin, ← Finset.mul_sum,
    hW.colSum_eq_one j, mul_one]

theorem mixing_mul_consensusLift {n : ℕ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix G W) (z : EuclideanSpace ℝ (Fin n)) :
    W * consensusLift z = consensusLift z := by
  ext i j
  simp only [Matrix.mul_apply, consensusLift_apply, ← Finset.sum_mul, hW.rowSum_eq_one i, one_mul]

theorem norm_mul_disagreementMat_le {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {σ : ℝ} (hσ : IsSpectralContraction W σ) (X : Matrix (Fin n) (Fin n) ℝ) :
    ‖W * disagreementMat X‖ ≤ σ * ‖disagreementMat X‖ := by
  have hsq : ‖W * disagreementMat X‖ ^ 2 ≤ (σ * ‖disagreementMat X‖) ^ 2 := by
    rw [mul_pow, frobenius_norm_sq_eq, frobenius_norm_sq_eq]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [← Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ disagreementMat X i j
    have hcc : WithLp.toLp 2 (Matrix.completeConsensus (Fin n) *ᵥ WithLp.ofLp c) = 0 := by
      ext i
      simp only [Matrix.completeConsensus_mulVec_apply, Fintype.card_fin, c,
        col_sum_disagreementMat_eq_zero, mul_zero, PiLp.zero_apply]
    have hcontr := hσ.2 c
    rw [hcc, sub_zero, sub_zero] at hcontr
    have hcontr_sq := pow_le_pow_left₀ (norm_nonneg _) hcontr 2
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hcontr_sq
    simpa only [PiLp.toLp_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Real.norm_eq_abs,
      sq_abs, c] using hcontr_sq
  exact le_of_sq_le_sq hsq (mul_nonneg hσ.1 (norm_nonneg _))

/-- Consensus–disagreement contraction bound for `W * X` relative to `consensusLift z` under a
connected mixing matrix `W` with spectral contraction `σ`. -/
theorem norm_mul_sub_consensusLift_sq_le {n : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsConnectedMixingMatrix G W)
    {σ : ℝ} (hσ : IsSpectralContraction W σ)
    (X : Matrix (Fin n) (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    ‖W * X - consensusLift z‖ ^ 2 ≤
      ‖consensusMat X - consensusLift z‖ ^ 2 + σ ^ 2 * ‖disagreementMat X‖ ^ 2 := by
  have hsplit : W * X - consensusLift z =
      (consensusMat X - consensusLift z) + W * disagreementMat X := by
    calc W * X - consensusLift z
        = W * (consensusMat X + disagreementMat X) - consensusLift z := by
          rw [consensusMat_add_disagreementMat]
      _ = (W * consensusMat X - consensusLift z) + W * disagreementMat X := by
          rw [Matrix.mul_add]; abel
      _ = (consensusMat X - consensusLift z) + W * disagreementMat X := by
          rw [consensusMat_eq_consensusLift, mixing_mul_consensusLift hW]
  have horth : inner ℝ (consensusMat X - consensusLift z) (W * disagreementMat X) = 0 := by
    rw [consensusMat_eq_consensusLift, ← consensusLift_sub, Matrix.frobenius_real_inner_eq_sum_mul,
      Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    calc ∑ i, consensusLift (consensusRowVec X - z) i j * (W * disagreementMat X) i j
        = (consensusRowVec X - z) j * ∑ i, (W * disagreementMat X) i j := by
          simp only [consensusLift_apply, Finset.mul_sum]
      _ = (consensusRowVec X - z) j * ∑ k, (∑ i, W i k) * disagreementMat X k j := by
          congr 1; simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
      _ = 0 := by simp only [hW.colSum_eq_one, one_mul, col_sum_disagreementMat_eq_zero, mul_zero]
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  have hW_sq := pow_le_pow_left₀ (norm_nonneg _) (norm_mul_disagreementMat_le hσ X) 2
  rw [mul_pow] at hW_sq; linarith

theorem norm_one_sub_mul_sub_consensusLift_sq_le {n : ℕ}
    (W X : Matrix (Fin n) (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    ‖(1 - W) * (X - consensusLift z)‖ ^ 2 ≤ ‖1 - W‖ ^ 2 * ‖X - consensusLift z‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (Matrix.frobenius_norm_mul (1 - W) (X - consensusLift z)) 2
  rwa [mul_pow] at h

end ConsensusDecomposition

/-! ### 5. Proposition 1 (`\label{prop:3points}`), Mismatch Generalization, and Erratum 3 -/

section Proposition3Points

private lemma sum_Icc_shift_eq {f : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hf0 : f 0 = 0) :
    ∑ t ∈ Finset.Icc 1 k, f (t - 1) = ∑ t ∈ Finset.Icc 1 (k - 1), f t := by
  have hmem : (1 : ℕ) ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
  rw [← Finset.add_sum_erase _ _ hmem, Nat.sub_self, hf0, zero_add]
  have herase : (Finset.Icc 1 k).erase 1 = Finset.Icc 2 k := by
    ext t; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [herase]
  refine Finset.sum_bij (fun t _ ↦ t - 1) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
  · intro a ha b hb _; rw [Finset.mem_Icc] at ha hb; omega
  · intro t ht; rw [Finset.mem_Icc] at ht
    exact ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel t 1⟩

private lemma sum_Icc_split_last {f : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) :
    ∑ t ∈ Finset.Icc 1 k, f t = (∑ t ∈ Finset.Icc 1 (k - 1), f t) + f k := by
  have hmem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hk, le_rfl⟩
  rw [← Finset.sum_erase_add _ _ hmem]
  have herase : (Finset.Icc 1 k).erase k = Finset.Icc 1 (k - 1) := by
    ext t; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [herase]

private lemma rhs_four_point_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B C D : E) :
    ‖A - B‖ ^ 2 - ‖A - C‖ ^ 2 + ‖C - D‖ ^ 2 ≤ ‖B - D‖ ^ 2 + ‖C - B‖ ^ 2 + ‖A - D‖ ^ 2 := by
  have h1 : ‖A - B‖ ^ 2 = ‖A - D‖ ^ 2 - 2 * inner ℝ (A - D) (B - D) + ‖B - D‖ ^ 2 := by
    rw [show A - B = (A - D) - (B - D) by abel, norm_sub_sq_real]
  have h2 : ‖A - C‖ ^ 2 = ‖A - B‖ ^ 2 - 2 * inner ℝ (A - B) (C - B) + ‖C - B‖ ^ 2 := by
    rw [show A - C = (A - B) - (C - B) by abel, norm_sub_sq_real]
  have h3 : ‖C - D‖ ^ 2 = ‖C - B‖ ^ 2 + 2 * inner ℝ (C - B) (B - D) + ‖B - D‖ ^ 2 := by
    rw [show C - D = (C - B) + (B - D) by abel, norm_add_sq_real]
  have h4 : inner ℝ (A - B) (C - B) = inner ℝ (A - D) (C - B) - inner ℝ (B - D) (C - B) := by
    rw [show A - B = (A - D) - (B - D) by abel, inner_sub_left]
  have h5 := real_inner_comm (A - D) (C - B)
  have h6 := real_inner_comm (B - D) (C - B)
  have hcs : 2 * inner ℝ (C - B) (A - D) ≤ ‖C - B‖ ^ 2 + ‖A - D‖ ^ 2 := by
    have := real_inner_le_norm (C - B) (A - D); nlinarith [sq_nonneg (‖C - B‖ - ‖A - D‖)]
  linarith

private lemma norm_inner_young_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g d w : E) {L a c : ℝ} (hLip : ‖g‖ ≤ L * ‖d‖) (hc : 0 < c) :
    -(a ^ 2 * L ^ 2 / (2 * c) * ‖w‖ ^ 2) ≤ -(a * inner ℝ g w) + (c / 2) * ‖d‖ ^ 2 := by
  have hinner_abs : |inner ℝ g w| ≤ L * ‖d‖ * ‖w‖ :=
    (abs_real_inner_le_norm g w).trans (mul_le_mul_of_nonneg_right hLip (norm_nonneg w))
  have hlower : -|a| * (L * ‖d‖ * ‖w‖) ≤ -(a * inner ℝ g w) := by
    have habs : -|a * inner ℝ g w| ≤ -(a * inner ℝ g w) := neg_le_neg (le_abs_self _)
    rw [abs_mul] at habs; linarith [mul_le_mul_of_nonneg_left hinner_abs (abs_nonneg a)]
  have h2c : 0 < 2 * c := by positivity
  suffices hscaled : 0 ≤ (2 * c) *
      (-|a| * (L * ‖d‖ * ‖w‖) + (c / 2) * ‖d‖ ^ 2 + a ^ 2 * L ^ 2 / (2 * c) * ‖w‖ ^ 2) by
    linarith [nonneg_of_mul_nonneg_right hscaled h2c]
  have hsq : 0 ≤ (c * ‖d‖ - |a| * L * ‖w‖) ^ 2 := sq_nonneg _
  have hfrac : (2 * c) * (a ^ 2 * L ^ 2 / (2 * c) * ‖w‖ ^ 2) = (|a| * L * ‖w‖) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]; field_simp [hc.ne']
  linarith [show (2 * c) * (-|a| * (L * ‖d‖ * ‖w‖) + (c / 2) * ‖d‖ ^ 2) +
      (|a| * L * ‖w‖) ^ 2 = (c * ‖d‖ - |a| * L * ‖w‖) ^ 2 by ring]

private lemma prop_3points_single_step {n : ℕ} {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (J : Fin n → (Fin n → ℝ) → ℝ) {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix G W) {σ : ℝ} (hσ : IsSpectralContraction W σ)
    (α lam θ η : ℕ → ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ jointSet Ω)
    {t : ℕ} (ht : 1 ≤ t) (hθ : 0 < θ t) (hη₀ : 0 < η t) (hη₁ : η t < 1) :
    θ t * α t * inner ℝ (augPseudoGradient J (admHat Ω hne hclosed hconv J W α lam X₀ t) +
        lam t • (augPseudoGradient J (admSeq Ω hne hclosed hconv J W α lam X₀ t) -
          augPseudoGradient J (admHat Ω hne hclosed hconv J W α lam X₀ (t - 1))))
        (admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1) - consensusLift xStar) +
      (θ t * (1 - η t) / 2) *
        ‖admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1) -
          admHat Ω hne hclosed hconv J W α lam X₀ t‖ ^ 2 +
      (θ t * η t / 2) *
        ‖admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1) -
          admSeq Ω hne hclosed hconv J W α lam X₀ t‖ ^ 2 +
      (θ t * (1 - η t) / 2) *
        ‖admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1) - consensusLift xStar‖ ^ 2 ≤
    θ t * ((1 + η t * ‖1 - W‖ ^ 2) / 2) *
        ‖consensusMat (admSeq Ω hne hclosed hconv J W α lam X₀ t) - consensusLift xStar‖ ^ 2 +
      θ t * (((1 - η t) * σ ^ 2 + η t * (1 + ‖1 - W‖ ^ 2)) / 2) *
        ‖disagreementMat (admSeq Ω hne hclosed hconv J W α lam X₀ t)‖ ^ 2 := by
  let X := admSeq Ω hne hclosed hconv J W α lam X₀
  let H := admHat Ω hne hclosed hconv J W α lam X₀
  let Xstar := consensusLift xStar
  let g := augPseudoGradient J (H t) +
    lam t • (augPseudoGradient J (X t) - augPseudoGradient J (H (t - 1)))
  have hXstar : Xstar ∈ augActionSet Ω := mem_augActionSet_consensusLift_iff.mpr hxStar
  have h3p := three_point_projection_le (nonempty_augActionSet hne) (isClosed_augActionSet hclosed)
    (convex_augActionSet hconv) (H t) g (α t) hXstar
  dsimp only at h3p
  rw [← admSeq_succ Ω hne hclosed hconv J W α lam X₀ ht] at h3p
  change α t * inner ℝ g (X (t + 1) - Xstar) + (1 / 2) * ‖H t - X (t + 1)‖ ^ 2 ≤
    (1 / 2) * ‖Xstar - H t‖ ^ 2 - (1 / 2) * ‖Xstar - X (t + 1)‖ ^ 2 at h3p
  rw [norm_sub_rev (H t) (X (t + 1)), norm_sub_rev Xstar (H t),
    norm_sub_rev Xstar (X (t + 1))] at h3p
  have hmul : θ t * α t * inner ℝ g (X (t + 1) - Xstar) +
      (θ t / 2) * ‖X (t + 1) - H t‖ ^ 2 ≤
      (θ t / 2) * ‖H t - Xstar‖ ^ 2 - (θ t / 2) * ‖X (t + 1) - Xstar‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left h3p hθ.le; linarith
  have hrhs2' := mul_le_mul_of_nonneg_left
    (rhs_four_point_bound (X (t + 1)) (X t) (H t) Xstar) (show 0 ≤ θ t * η t / 2 by positivity)
  have hsplit := norm_sub_consensusLift_sq_eq (X t) xStar
  have hH_bound := norm_mul_sub_consensusLift_sq_le hW hσ (X t) xStar
  have hHX_eq : H t - X t = -((1 - W) * (X t - Xstar)) := by
    have hWX : W * Xstar = Xstar := mixing_mul_consensusLift hW xStar
    calc H t - X t = W * X t - X t := rfl
      _ = -((1 - W) * (X t - Xstar)) := by rw [sub_mul, one_mul, mul_sub, hWX]; abel
  have hHX_bound : ‖H t - X t‖ ^ 2 ≤
      ‖1 - W‖ ^ 2 * (‖consensusMat (X t) - Xstar‖ ^ 2 + ‖disagreementMat (X t)‖ ^ 2) := by
    rw [hHX_eq, norm_neg, ← hsplit]; exact norm_one_sub_mul_sub_consensusLift_sq_le W (X t) xStar
  have h1mη : 0 ≤ θ t * (1 - η t) / 2 := by have : 0 < 1 - η t := sub_pos.mpr hη₁; positivity
  have hmain : θ t * α t * inner ℝ g (X (t + 1) - Xstar) +
      (θ t * (1 - η t) / 2) * ‖X (t + 1) - H t‖ ^ 2 +
      (θ t * η t / 2) * ‖X (t + 1) - X t‖ ^ 2 +
      (θ t * (1 - η t) / 2) * ‖X (t + 1) - Xstar‖ ^ 2 ≤
      (θ t * (1 - η t) / 2) * ‖H t - Xstar‖ ^ 2 +
      (θ t * η t / 2) * (‖X t - Xstar‖ ^ 2 + ‖H t - X t‖ ^ 2) := by linarith
  have hbound1 := mul_le_mul_of_nonneg_left hH_bound h1mη
  have hbound2 := mul_le_mul_of_nonneg_left (add_le_add hsplit.le hHX_bound)
    (show 0 ≤ θ t * η t / 2 by positivity)
  refine (hmain.trans (add_le_add hbound1 hbound2)).trans_eq ?_; ring

private lemma prop_3points_core {n : ℕ} {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_own L_other : Fin n → ℝ}
    (hlip : IsGlobalLipschitzGame J L_own L_other)
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix G W) {σ : ℝ} (hσ : IsSpectralContraction W σ)
    {α lam θ η : ℕ → ℝ} (X₀ : Matrix (Fin n) (Fin n) ℝ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ jointSet Ω)
    (hθ : ∀ t, 0 < θ t) (hη₀ : ∀ t, 0 < η t) (hη₁ : ∀ t, η t < 1)
    {p : ℝ} (hp : 0 < p) (hquad : ∀ t ≥ 1, θ t * lipConst L_own L_other ^ 2 * α t ^ 2 * lam t ^ 2 ≤
      p * θ (t - 1) * η t * (1 - η (t - 1)))
    {k : ℕ} (hk : 1 ≤ k) (slack : ℕ → ℝ)
    (hslack : ∀ t ∈ Finset.Icc 1 (k - 1),
      -(slack t * ‖admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1) - consensusLift xStar‖ ^ 2) ≤
        -((θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1)) *
          inner ℝ (augPseudoGradient J (admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1)) -
              augPseudoGradient J (admHat Ω hne hclosed hconv J W α lam X₀ t))
            (admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1) - consensusLift xStar)) +
        (1 - p) * (θ t * (1 - η t) / 2) *
          ‖admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1) -
            admHat Ω hne hclosed hconv J W α lam X₀ t‖ ^ 2)
    (hslk : 0 ≤ slack k) :
    ∑ t ∈ Finset.Icc 1 k,
      (θ t * α t * inner ℝ (augPseudoGradient J (admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1)))
          (admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1) - consensusLift xStar) +
        (θ t * (1 - η t) / 2 - slack t) *
          ‖admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1) - consensusLift xStar‖ ^ 2) -
      lipConst L_own L_other ^ 2 * θ k * α k ^ 2 / (2 * (1 - η k)) *
        ‖admSeq Ω hne hclosed hconv J W α lam X₀ (k + 1) - consensusLift xStar‖ ^ 2 ≤
    ∑ t ∈ Finset.Icc 1 k,
      (θ t * ((1 + η t * ‖1 - W‖ ^ 2) / 2) *
          ‖consensusMat (admSeq Ω hne hclosed hconv J W α lam X₀ t) - consensusLift xStar‖ ^ 2 +
        θ t * (((1 - η t) * σ ^ 2 + η t * (1 + ‖1 - W‖ ^ 2)) / 2) *
          ‖disagreementMat (admSeq Ω hne hclosed hconv J W α lam X₀ t)‖ ^ 2) := by
  let X := admSeq Ω hne hclosed hconv J W α lam X₀
  let H := admHat Ω hne hclosed hconv J W α lam X₀
  let L := lipConst L_own L_other
  let Xstar := consensusLift xStar
  let d : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ augPseudoGradient J (X (t + 1)) - augPseudoGradient J (H t)
  let u : ℕ → ℝ := fun t ↦ inner ℝ (d t) (X (t + 1) - Xstar)
  let s : ℕ → ℝ := fun t ↦ (θ t * (1 - η t) / 2) * ‖X (t + 1) - H t‖ ^ 2
  let δ : ℕ → ℝ := fun t ↦ θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1)
  have hd0 : d 0 = 0 := by simp [d, X, H, admSeq_one, admSeq_zero, admHat_def]
  have hu0 : u 0 = 0 := by simp [u, hd0]
  have hs0 : s 0 = 0 := by simp [s, X, H, admSeq_one, admSeq_zero, admHat_def]
  have hsum_step :
      ∑ t ∈ Finset.Icc 1 k,
        (θ t * α t * inner ℝ (augPseudoGradient J (H t) + lam t • d (t - 1))
            (X (t + 1) - Xstar) +
          s t + (θ t * η t / 2) * ‖X (t + 1) - X t‖ ^ 2 +
          (θ t * (1 - η t) / 2) * ‖X (t + 1) - Xstar‖ ^ 2) ≤
      ∑ t ∈ Finset.Icc 1 k,
        (θ t * ((1 + η t * ‖1 - W‖ ^ 2) / 2) * ‖consensusMat (X t) - Xstar‖ ^ 2 +
          θ t * (((1 - η t) * σ ^ 2 + η t * (1 + ‖1 - W‖ ^ 2)) / 2) *
            ‖disagreementMat (X t)‖ ^ 2) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hsub : t - 1 + 1 = t := Nat.sub_add_cancel (Finset.mem_Icc.mp ht).1
    dsimp only [d, s, X, H, Xstar]; rw [hsub]
    exact prop_3points_single_step hne hclosed hconv J hW hσ α lam θ η X₀ hxStar
      (Finset.mem_Icc.mp ht).1 (hθ t) (hη₀ t) (hη₁ t)
  have hsplit_inner : ∀ t ∈ Finset.Icc 1 k,
      θ t * α t * inner ℝ (augPseudoGradient J (H t) + lam t • d (t - 1)) (X (t + 1) - Xstar) =
        θ t * α t * inner ℝ (augPseudoGradient J (X (t + 1))) (X (t + 1) - Xstar) +
        (θ t * α t * lam t * u (t - 1) - θ t * α t * u t) +
        θ t * α t * lam t * inner ℝ (d (t - 1)) (X (t + 1) - X t) := by
    intro t ht
    have hsub : t - 1 + 1 = t := Nat.sub_add_cancel (Finset.mem_Icc.mp ht).1
    have hrew : augPseudoGradient J (H t) + lam t • d (t - 1) =
        augPseudoGradient J (X (t + 1)) - d t + lam t • d (t - 1) := by dsimp only [d]; abel
    have hsplit_dx : X (t + 1) - Xstar = (X t - Xstar) + (X (t + 1) - X t) := by abel
    rw [hrew, inner_add_left, inner_sub_left, Matrix.frobenius_inner_smul_left, conj_trivial]
    conv_lhs => arg 2; arg 2; arg 2; rw [hsplit_dx, inner_add_right]
    dsimp only [u]; rw [hsub]; ring
  have hshift_u :
      ∑ t ∈ Finset.Icc 1 k, (θ t * α t * lam t * u (t - 1) - θ t * α t * u t) =
        -(∑ t ∈ Finset.Icc 1 (k - 1), δ t * u t) - θ k * α k * u k := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ t ∈ Finset.Icc 1 k, θ t * α t * lam t * u (t - 1) =
        ∑ t ∈ Finset.Icc 1 (k - 1), θ (t + 1) * α (t + 1) * lam (t + 1) * u t := by
      have h := sum_Icc_shift_eq (f := fun r ↦ θ (r + 1) * α (r + 1) * lam (r + 1) * u r)
        hk (by simp [hu0])
      refine (Finset.sum_congr rfl fun t ht ↦ ?_).trans h
      rw [Nat.sub_add_cancel (Finset.mem_Icc.mp ht).1]
    rw [h1, sum_Icc_split_last (f := fun t ↦ θ t * α t * u t) hk, sub_add_eq_sub_sub,
      ← Finset.sum_sub_distrib]
    congr 1; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; dsimp only [δ]; ring
  have hshift_s :
      ∑ t ∈ Finset.Icc 1 k, s t =
        ∑ t ∈ Finset.Icc 1 k, (p * s (t - 1)) +
        ∑ t ∈ Finset.Icc 1 (k - 1), ((1 - p) * s t) + s k := by
    have hdecomp : ∑ t ∈ Finset.Icc 1 k, s t =
        ∑ t ∈ Finset.Icc 1 k, (p * s t) + ∑ t ∈ Finset.Icc 1 k, ((1 - p) * s t) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    have hs1 := sum_Icc_shift_eq (f := fun t ↦ p * s t) hk (by simp [hs0])
    have hs2 := sum_Icc_split_last (f := fun t ↦ p * s t) hk
    have hs3 := sum_Icc_split_last (f := fun t ↦ (1 - p) * s t) hk
    linarith
  have hextrap_sum :
      0 ≤ ∑ t ∈ Finset.Icc 1 k,
        (θ t * α t * lam t * inner ℝ (d (t - 1)) (X (t + 1) - X t) +
          (θ t * η t / 2) * ‖X (t + 1) - X t‖ ^ 2 + p * s (t - 1)) := by
    refine Finset.sum_nonneg fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hθprev := hθ (t - 1)
    have h1mηprev : 0 < 1 - η (t - 1) := sub_pos.mpr (hη₁ (t - 1))
    have hsub : t - 1 + 1 = t := Nat.sub_add_cancel ht1
    dsimp only [s, d]; rw [hsub]
    have hbd := norm_inner_young_bound (augPseudoGradient J (X t) - augPseudoGradient J (H (t - 1)))
      (X t - H (t - 1)) (X (t + 1) - X t) (a := -(θ t * α t * lam t))
      (c := p * θ (t - 1) * (1 - η (t - 1)))
      (norm_augPseudoGradient_sub_le_univ hlip (X t) (H (t - 1))) (by positivity)
    have hq : (θ t * α t * lam t) ^ 2 * lipConst L_own L_other ^ 2 /
          (2 * (p * θ (t - 1) * (1 - η (t - 1)))) ≤ θ t * η t / 2 := by
      have hden : 0 < 2 * (p * θ (t - 1) * (1 - η (t - 1))) := by positivity
      rw [div_le_iff₀ hden]
      have hmul := mul_le_mul_of_nonneg_left (hquad t ht1) (hθ t).le
      nlinarith
    have hnorm_le := mul_le_mul_of_nonneg_right hq (sq_nonneg ‖X (t + 1) - X t‖)
    rw [neg_sq] at hbd; linarith
  have hslack_full :
      -(∑ t ∈ Finset.Icc 1 k, slack t * ‖X (t + 1) - Xstar‖ ^ 2) ≤
      ∑ t ∈ Finset.Icc 1 (k - 1), (-(δ t * u t) + (1 - p) * s t) := by
    rw [sum_Icc_split_last (f := fun t ↦ slack t * ‖X (t + 1) - Xstar‖ ^ 2) hk]
    have hk_le : -(slack k * ‖X (k + 1) - Xstar‖ ^ 2) ≤ 0 :=
      neg_nonpos.mpr (mul_nonneg hslk (sq_nonneg _))
    have hmid : -(∑ t ∈ Finset.Icc 1 (k - 1), slack t * ‖X (t + 1) - Xstar‖ ^ 2) ≤
        ∑ t ∈ Finset.Icc 1 (k - 1), (-(δ t * u t) + (1 - p) * s t) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      simpa only [X, H, Xstar, δ, u, s, mul_assoc] using hslack t ht
    linarith
  have htail : -(L ^ 2 * θ k * α k ^ 2 / (2 * (1 - η k)) * ‖X (k + 1) - Xstar‖ ^ 2) ≤
      -(θ k * α k * u k) + s k := by
    have hθk := hθ k
    have h1mηk : 0 < 1 - η k := sub_pos.mpr (hη₁ k)
    have hbd := norm_inner_young_bound (d k) (X (k + 1) - H k) (X (k + 1) - Xstar)
      (a := θ k * α k) (c := θ k * (1 - η k))
      (norm_augPseudoGradient_sub_le_univ hlip (X (k + 1)) (H k)) (by positivity)
    have hcoef : (θ k * α k) ^ 2 * L ^ 2 / (2 * (θ k * (1 - η k))) =
        L ^ 2 * θ k * α k ^ 2 / (2 * (1 - η k)) := by
      field_simp [hθk.ne', h1mηk.ne']
    rwa [hcoef] at hbd
  have hrearr :
      ∑ t ∈ Finset.Icc 1 k,
        (θ t * α t * inner ℝ (augPseudoGradient J (H t) + lam t • d (t - 1))
            (X (t + 1) - Xstar) +
          s t + (θ t * η t / 2) * ‖X (t + 1) - X t‖ ^ 2 +
          (θ t * (1 - η t) / 2) * ‖X (t + 1) - Xstar‖ ^ 2) =
      ∑ t ∈ Finset.Icc 1 k,
        (θ t * α t * inner ℝ (augPseudoGradient J (X (t + 1))) (X (t + 1) - Xstar) +
          (θ t * (1 - η t) / 2) * ‖X (t + 1) - Xstar‖ ^ 2) +
      ∑ t ∈ Finset.Icc 1 k,
        (θ t * α t * lam t * inner ℝ (d (t - 1)) (X (t + 1) - X t) +
          (θ t * η t / 2) * ‖X (t + 1) - X t‖ ^ 2 + p * s (t - 1)) +
      ∑ t ∈ Finset.Icc 1 (k - 1), (-(δ t * u t) + (1 - p) * s t) +
      (-(θ k * α k * u k) + s k) := by
    have hcongr := Finset.sum_congr rfl hsplit_inner
    simp only [Finset.sum_add_distrib] at hcongr ⊢
    rw [hcongr, hshift_u, hshift_s, Finset.sum_neg_distrib]
    ring
  have hlhs_split :
      ∑ t ∈ Finset.Icc 1 k,
        (θ t * α t * inner ℝ (augPseudoGradient J (X (t + 1))) (X (t + 1) - Xstar) +
          (θ t * (1 - η t) / 2 - slack t) * ‖X (t + 1) - Xstar‖ ^ 2) =
      ∑ t ∈ Finset.Icc 1 k,
        (θ t * α t * inner ℝ (augPseudoGradient J (X (t + 1))) (X (t + 1) - Xstar) +
          (θ t * (1 - η t) / 2) * ‖X (t + 1) - Xstar‖ ^ 2) -
      ∑ t ∈ Finset.Icc 1 k, slack t * ‖X (t + 1) - Xstar‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hlhs_split]; linarith

/-- **Three-point descent inequality (`\label{prop:3points}`, under global Lipschitz continuity)**:
three-point descent inequality for ADM iterates `X^t = admSeq ... t` relative to any consensus
matrix `Xstar = consensusLift xStar` with `xStar ∈ jointSet Ω`. -/
theorem prop_3points {n : ℕ} {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_own L_other : Fin n → ℝ}
    (hlip : IsGlobalLipschitzGame J L_own L_other)
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix G W) {σ : ℝ} (hσ : IsSpectralContraction W σ)
    {α lam θ η : ℕ → ℝ} (X₀ : Matrix (Fin n) (Fin n) ℝ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ jointSet Ω)
    (hθ : ∀ t, 0 < θ t) (hη₀ : ∀ t, 0 < η t) (hη₁ : ∀ t, η t < 1)
    (hquad : ∀ t ≥ 1, θ t * lipConst L_own L_other ^ 2 * α t ^ 2 * lam t ^ 2 ≤
      θ (t - 1) * η t * (1 - η (t - 1)))
    (htele : ∀ t ≥ 1, θ (t + 1) * α (t + 1) * lam (t + 1) = θ t * α t)
    {k : ℕ} (hk : 1 ≤ k) :
    let X := admSeq Ω hne hclosed hconv J W α lam X₀
    let L := lipConst L_own L_other
    let Xstar := consensusLift xStar
    let b₁ := fun t ↦ (1 + η t * ‖1 - W‖ ^ 2) / 2
    let b₂ := fun t ↦ ((1 - η t) * σ ^ 2 + η t * (1 + ‖1 - W‖ ^ 2)) / 2
    ∑ t ∈ Finset.Icc 1 k,
      (θ t * α t * inner ℝ (augPseudoGradient J (X (t + 1))) (X (t + 1) - Xstar) +
        (θ t * (1 - η t) / 2) * ‖X (t + 1) - Xstar‖ ^ 2) -
      L ^ 2 * θ k * α k ^ 2 / (2 * (1 - η k)) * ‖X (k + 1) - Xstar‖ ^ 2 ≤
    ∑ t ∈ Finset.Icc 1 k,
      (θ t * b₁ t * ‖consensusMat (X t) - Xstar‖ ^ 2 +
        θ t * b₂ t * ‖disagreementMat (X t)‖ ^ 2) := by
  have hcore := prop_3points_core hne hclosed hconv hlip hW hσ X₀ hxStar hθ hη₀ hη₁
    (p := 1) one_pos (fun t ht ↦ by simpa only [one_mul] using hquad t ht) hk (fun _ ↦ 0)
    (fun t ht ↦ by
      have h0 : θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1) = 0 :=
        sub_eq_zero.mpr (htele t (Finset.mem_Icc.mp ht).1).symm
      simp [h0])
    le_rfl
  simpa only [sub_zero] using hcore

/-- Mismatch generalization of `prop_3points` without exact telescoping, splitting
`(θ t * (1 - η t)) / 2` into two quarters: one absorbs the extrapolation cross-terms and the
other absorbs the telescoping mismatch, yielding the slack term
`(θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1))² * L² / (θ t * (1 - η t))`. -/
theorem prop_3points_with_mismatch {n : ℕ} {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    {J : Fin n → (Fin n → ℝ) → ℝ} {L_own L_other : Fin n → ℝ}
    (hlip : IsGlobalLipschitzGame J L_own L_other)
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix G W) {σ : ℝ} (hσ : IsSpectralContraction W σ)
    {α lam θ η : ℕ → ℝ} (X₀ : Matrix (Fin n) (Fin n) ℝ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ jointSet Ω)
    (hθ : ∀ t, 0 < θ t) (hη₀ : ∀ t, 0 < η t) (hη₁ : ∀ t, η t < 1)
    (hquad : ∀ t ≥ 1, θ t * lipConst L_own L_other ^ 2 * α t ^ 2 * lam t ^ 2 ≤
      θ (t - 1) * η t * (1 - η (t - 1)) / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    let X := admSeq Ω hne hclosed hconv J W α lam X₀
    let L := lipConst L_own L_other
    let Xstar := consensusLift xStar
    let b₁ := fun t ↦ (1 + η t * ‖1 - W‖ ^ 2) / 2
    let b₂ := fun t ↦ ((1 - η t) * σ ^ 2 + η t * (1 + ‖1 - W‖ ^ 2)) / 2
    ∑ t ∈ Finset.Icc 1 k,
      (θ t * α t * inner ℝ (augPseudoGradient J (X (t + 1))) (X (t + 1) - Xstar) +
        (θ t * (1 - η t) / 2 -
          (θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1)) ^ 2 * L ^ 2 /
            (θ t * (1 - η t))) * ‖X (t + 1) - Xstar‖ ^ 2) -
      L ^ 2 * θ k * α k ^ 2 / (2 * (1 - η k)) * ‖X (k + 1) - Xstar‖ ^ 2 ≤
    ∑ t ∈ Finset.Icc 1 k,
      (θ t * b₁ t * ‖consensusMat (X t) - Xstar‖ ^ 2 +
        θ t * b₂ t * ‖disagreementMat (X t)‖ ^ 2) := by
  let slack : ℕ → ℝ := fun t ↦
    (θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1)) ^ 2 *
      lipConst L_own L_other ^ 2 / (θ t * (1 - η t))
  have hslk : 0 ≤ slack k := by
    have hθk := hθ k; have h1mηk : 0 < 1 - η k := sub_pos.mpr (hη₁ k)
    dsimp only [slack]; positivity
  exact prop_3points_core hne hclosed hconv hlip hW hσ X₀ hxStar hθ hη₀ hη₁
    (p := 1 / 2) one_half_pos (fun t ht ↦ by linarith [hquad t ht]) hk slack
    (fun t _ ↦ by
      have h1mηt : 0 < 1 - η t := sub_pos.mpr (hη₁ t)
      have hθt := hθ t
      have hsl := norm_inner_young_bound
        (augPseudoGradient J (admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1)) -
          augPseudoGradient J (admHat Ω hne hclosed hconv J W α lam X₀ t))
        (admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1) -
          admHat Ω hne hclosed hconv J W α lam X₀ t)
        (admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1) - consensusLift xStar)
        (a := θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1)) (c := θ t * (1 - η t) / 2)
        (norm_augPseudoGradient_sub_le_univ hlip _ _) (by positivity)
      have heq1 : (θ t * α t - θ (t + 1) * α (t + 1) * lam (t + 1)) ^ 2 *
          lipConst L_own L_other ^ 2 / (2 * (θ t * (1 - η t) / 2)) = slack t := by
        dsimp only [slack]; ring
      have heq2 : θ t * (1 - η t) / 2 / 2 = (1 - (1 / 2 : ℝ)) * (θ t * (1 - η t) / 2) := by ring
      simpa only [heq1, heq2] using hsl)
    hslk

section Erratum3

private def erratum3Omega : Fin 2 → Set ℝ := fun _ ↦ Set.Icc 0 1
private noncomputable def erratum3Phi (y : ℝ) : ℝ := y ^ 2 / 2 + 500 * (max (-y) 0) ^ 2
private noncomputable def erratum3Cost : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ erratum3Phi (x i)

private lemma erratum3Cost_update (i : Fin 2) (x : Fin 2 → ℝ) :
    (fun y ↦ erratum3Cost i (Function.update x i y)) = erratum3Phi := by ext y; simp [erratum3Cost]

private lemma convexOn_erratum3Phi : ConvexOn ℝ Set.univ erratum3Phi := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only [smul_eq_mul, erratum3Phi]
  have hb_eq : b = 1 - a := by linarith
  have hsq1 : (a * x + b * y) ^ 2 / 2 ≤ a * (x ^ 2 / 2) + b * (y ^ 2 / 2) := by
    have hd : a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2 =
        a * b * (x - y) ^ 2 / 2 := by rw [hb_eq]; ring
    linarith [show 0 ≤ a * b * (x - y) ^ 2 / 2 by positivity]
  have hmax_le : max (-(a * x + b * y)) 0 ≤ a * max (-x) 0 + b * max (-y) 0 := by
    refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
      (mul_nonneg hb (le_max_right _ _)))
    calc -(a * x + b * y) = a * (-x) + b * (-y) := by ring
      _ ≤ a * max (-x) 0 + b * max (-y) 0 :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  have hsq2 : (max (-(a * x + b * y)) 0) ^ 2 ≤ a * (max (-x) 0) ^ 2 + b * (max (-y) 0) ^ 2 := by
    have h1 := pow_le_pow_left₀ (le_max_right _ _) hmax_le 2
    have h2 : (a * max (-x) 0 + b * max (-y) 0) ^ 2 ≤
        a * (max (-x) 0) ^ 2 + b * (max (-y) 0) ^ 2 := by
      have hd : a * (max (-x) 0) ^ 2 + b * (max (-y) 0) ^ 2 -
          (a * max (-x) 0 + b * max (-y) 0) ^ 2 =
          a * b * (max (-x) 0 - max (-y) 0) ^ 2 := by rw [hb_eq]; ring
      linarith [show 0 ≤ a * b * (max (-x) 0 - max (-y) 0) ^ 2 by positivity]
    exact h1.trans h2
  linarith

private lemma hasDerivAt_erratum3Phi (y : ℝ) :
    HasDerivAt erratum3Phi (y - 1000 * max (-y) 0) y := by
  rcases lt_trichotomy y 0 with hy_lt | rfl | hy_gt
  · have hev : erratum3Phi =ᶠ[𝓝 y] fun z : ℝ ↦ (1001 / 2) * z ^ 2 := by
      filter_upwards [Iio_mem_nhds hy_lt] with z hz
      rw [erratum3Phi, max_eq_left (by linarith [Set.mem_Iio.mp hz] : 0 ≤ -z)]; ring
    have hd : HasDerivAt (fun z : ℝ ↦ (1001 / 2) * z ^ 2) (1001 * y) y := by
      convert ((hasDerivAt_pow 2 y).const_mul (1001 / 2 : ℝ)) using 1; ring
    exact (hd.congr_of_eventuallyEq hev).congr_deriv
      (by rw [max_eq_left (by linarith : 0 ≤ -y)]; ring)
  · rw [hasDerivAt_iff_tendsto_slope]
    have h0 : erratum3Phi 0 = 0 := by simp [erratum3Phi]
    have hbound : ∀ t : ℝ, ‖slope erratum3Phi 0 t‖ ≤ (1001 / 2) * ‖t‖ := by
      intro t; rcases eq_or_ne t 0 with rfl | ht
      · simp
      · rw [slope_def_field, sub_zero, h0, sub_zero]
        have hphi_nonneg : 0 ≤ erratum3Phi t := by dsimp only [erratum3Phi]; positivity
        have hmax_sq : (max (-t) 0) ^ 2 ≤ t ^ 2 := by
          rcases le_total t 0 with hle | hge
          · rw [max_eq_left (by linarith : 0 ≤ -t), neg_sq]
          · rw [max_eq_right (by linarith : -t ≤ 0), zero_pow two_ne_zero]; positivity
        have hphi_le : erratum3Phi t ≤ (1001 / 2) * t ^ 2 := by dsimp only [erratum3Phi]; linarith
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hphi_nonneg, Real.norm_eq_abs,
          div_le_iff₀ (abs_pos.mpr ht)]
        calc erratum3Phi t ≤ (1001 / 2) * t ^ 2 := hphi_le
          _ = (1001 / 2) * |t| * |t| := by rw [← sq_abs t]; ring
    have hlim : Tendsto (fun t : ℝ ↦ (1001 / 2) * ‖t‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1001 / 2 : ℝ))).mul
        (continuous_norm.continuousAt (x := (0 : ℝ)) |>.mono_left nhdsWithin_le_nhds)
    simpa only [neg_zero, max_self, mul_zero, sub_zero] using
      squeeze_zero_norm' (Eventually.of_forall hbound) hlim
  · have hev : erratum3Phi =ᶠ[𝓝 y] fun z : ℝ ↦ z ^ 2 / 2 := by
      filter_upwards [Ioi_mem_nhds hy_gt] with z hz
      rw [erratum3Phi, max_eq_right (by linarith [Set.mem_Ioi.mp hz] : -z ≤ 0)]; ring
    have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) y y := by
      convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
    exact (hd.congr_of_eventuallyEq hev).congr_deriv
      (by rw [max_eq_right (by linarith : -y ≤ 0)]; ring)

private lemma contDiff_erratum3Phi : ContDiff ℝ 1 erratum3Phi := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_erratum3Phi y).differentiableAt, ?_⟩
  rw [show deriv erratum3Phi = fun y : ℝ ↦ y - 1000 * max (-y) 0 from
    funext fun y ↦ (hasDerivAt_erratum3Phi y).deriv]
  fun_prop

private lemma partialDeriv_erratum3Cost (i : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv erratum3Cost i x = x i - 1000 * max (-(x i)) 0 := by
  rw [partialDeriv_apply, erratum3Cost_update, (hasDerivAt_erratum3Phi (x i)).deriv]

private lemma isConnectedMixingMatrix_completeConsensus_two :
    IsConnectedMixingMatrix (⊤ : SimpleGraph (Fin 2)) (Matrix.completeConsensus (Fin 2)) := by
  refine ⟨⟨fun u v ↦ ?_⟩, fun i j ↦ ?_, Matrix.isSymm_completeConsensus (Fin 2),
    fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases u <;> fin_cases v
    exacts [.rfl, SimpleGraph.Adj.reachable (by decide),
      SimpleGraph.Adj.reachable (by decide), .rfl]
  · simp [Matrix.completeConsensus_apply]
  · simp [Matrix.completeConsensus_apply]
  · simp [Matrix.completeConsensus_apply, hij]

private lemma erratum3_prop_3points_ineq
    (hne : ∀ i : Fin 2, (erratum3Omega i).Nonempty)
    (hclosed : ∀ i : Fin 2, IsClosed (erratum3Omega i))
    (hconv : ∀ i : Fin 2, Convex ℝ (erratum3Omega i))
    {η₀ ε : ℝ} (hη₀_lt : η₀ < 1) (hη₀_lt_small : η₀ < 1 / 2000) (h1pε_pos : 0 < 1 + ε)
    (hL_eq : lipConst (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (0 : ℝ)) = 1)
    (hη_quad : η₀ * (1 - η₀) = (1 / 100 : ℝ) ^ 2) :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.completeConsensus (Fin 2)
    let α : ℕ → ℝ := fun _ ↦ 1 / 100
    let η : ℕ → ℝ := fun _ ↦ η₀
    let lam : ℕ → ℝ := fun _ ↦ 1 / (1 + ε)
    let θ : ℕ → ℝ := fun t ↦ (1 + ε) ^ t
    let X₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -(1 / 100)], ![-(1 / 100), 0]]
    let X := admSeq erratum3Omega hne hclosed hconv erratum3Cost W α lam X₀
    ∑ t ∈ Finset.Icc 1 1,
      (θ t * ((1 + η t * ‖1 - W‖ ^ 2) / 2) * ‖consensusMat (X t) - consensusLift 0‖ ^ 2 +
        θ t * (((1 - η t) * (0 : ℝ) ^ 2 + η t * (1 + ‖1 - W‖ ^ 2)) / 2) *
          ‖disagreementMat (X t)‖ ^ 2) <
    ∑ t ∈ Finset.Icc 1 1,
      (θ t * α t * inner ℝ (augPseudoGradient erratum3Cost (X (t + 1)))
          (X (t + 1) - consensusLift 0) +
        (θ t * (1 - η t) / 2) * ‖X (t + 1) - consensusLift 0‖ ^ 2) -
      lipConst (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (0 : ℝ)) ^ 2 * θ 1 * α 1 ^ 2 /
        (2 * (1 - η 1)) * ‖X (1 + 1) - consensusLift 0‖ ^ 2 := by
  intro W α η lam θ X₀ X
  let H := admHat erratum3Omega hne hclosed hconv erratum3Cost W α lam X₀
  have hX1_eq : X 1 = Matrix.of ![![-(1 / 200 : ℝ), -(1 / 200)], ![-(1 / 200), -(1 / 200)]] := by
    ext i j; dsimp only [X]; rw [admSeq_one, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [W, Matrix.completeConsensus_apply, X₀] <;> norm_num
  have hH0_eq : H 0 = X 1 := rfl
  have hH1_eq : H 1 = X 1 := by
    ext i j; change (W * X 1) i j = X 1 i j; rw [Matrix.mul_apply, Fin.sum_univ_two, hX1_eq]
    fin_cases i <;> fin_cases j <;> simp [W, Matrix.completeConsensus_apply] <;> norm_num
  have hX2_diag : ∀ i : Fin 2, X 2 i i = 901 / 20000 := by
    intro i; change admSeq erratum3Omega hne hclosed hconv erratum3Cost W α lam X₀ (1 + 1) i i =
      901 / 20000
    rw [admSeq_diag_eq _ hne hclosed hconv _ _ _ _ _ le_rfl i]
    change GameTheory.hilbertProjection (erratum3Omega i) (hne i) (hclosed i).isComplete
        (hconv i) (H 1 i i - α 1 * (partialDeriv erratum3Cost i (H 1 i) +
          lam 1 * (partialDeriv erratum3Cost i (X 1 i) -
            partialDeriv erratum3Cost i (H 0 i)))) = 901 / 20000
    rw [hH0_eq, hH1_eq, sub_self, mul_zero, add_zero, partialDeriv_erratum3Cost]
    have hX1_ii : X 1 i i = -(1 / 200 : ℝ) := by rw [hX1_eq]; fin_cases i <;> simp
    rw [hX1_ii, max_eq_left (by norm_num : (0 : ℝ) ≤ -(-(1 / 200)))]
    rw [show -(1 / 200 : ℝ) - α 1 * (-(1 / 200) - 1000 * -(-(1 / 200))) = 901 / 20000 by
      simp only [α]; norm_num]
    exact GameTheory.hilbertProjection_eq_self (hne i) (hclosed i).isComplete (hconv i)
      (by simp [erratum3Omega]; norm_num)
  have hX2_off : ∀ {i j : Fin 2}, i ≠ j → X 2 i j = -(1 / 200 : ℝ) := by
    intro i j hij
    change admSeq erratum3Omega hne hclosed hconv erratum3Cost W α lam X₀ (1 + 1) i j = -(1 / 200)
    rw [admSeq_offdiag_eq _ hne hclosed hconv _ _ _ _ _ le_rfl hij]
    change H 1 i j = -(1 / 200); rw [hH1_eq, hX1_eq]; fin_cases i <;> fin_cases j <;> simp_all
  have hX2_eq : X 2 = Matrix.of ![![901 / 20000, -(1 / 200)], ![-(1 / 200), 901 / 20000]] := by
    ext i j; fin_cases i <;> fin_cases j
    exacts [hX2_diag 0, hX2_off (by decide), hX2_off (by decide), hX2_diag 1]
  have hcons_X1 : consensusMat (X 1) = X 1 := by
    ext i j; rw [consensusMat_apply, Fin.sum_univ_two, hX1_eq]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hdis_X1 : disagreementMat (X 1) = 0 := by rw [disagreementMat_def, hcons_X1, sub_self]
  have hnorm_X1_sq : ‖consensusMat (X 1) - consensusLift 0‖ ^ 2 = 1 / 10000 := by
    rw [hcons_X1, consensusLift_zero, sub_zero, frobenius_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hX1_eq]; norm_num
  have hnorm_1mW_sq : ‖1 - W‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [W, Matrix.completeConsensus_apply, Matrix.sub_apply]; norm_num
  have hnorm_X2_sq : ‖X 2 - consensusLift 0‖ ^ 2 = 821801 / 200000000 := by
    rw [consensusLift_zero, sub_zero, frobenius_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hX2_eq]; norm_num
  have hinner_X2 :
      inner ℝ (augPseudoGradient erratum3Cost (X 2)) (X 2 - consensusLift 0) =
        811801 / 200000000 := by
    rw [consensusLift_zero, sub_zero, inner_augPseudoGradient_diag_eq, Fin.sum_univ_two,
      partialDeriv_erratum3Cost, partialDeriv_erratum3Cost, hX2_eq]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [max_eq_right (by norm_num : -(901 / 20000 : ℝ) ≤ 0)]; norm_num
  have hIcc1 : (Finset.Icc 1 1 : Finset ℕ) = {1} := by decide
  rw [hIcc1, Finset.sum_singleton, Finset.sum_singleton, hdis_X1, norm_zero, zero_pow two_ne_zero,
    mul_zero, add_zero, hnorm_X1_sq, hnorm_1mW_sq, hL_eq, hnorm_X2_sq, hinner_X2]
  have hθ1_pos : 0 < θ 1 := pow_pos h1pε_pos 1
  have hrew_lhs :
      θ 1 * α 1 * (811801 / 200000000) + θ 1 * (1 - η 1) / 2 * (821801 / 200000000) -
        1 ^ 2 * θ 1 * α 1 ^ 2 / (2 * (1 - η 1)) * (821801 / 200000000) =
      θ 1 * (α 1 * (811801 / 200000000) + ((1 - 2 * η 1) / 2) * (821801 / 200000000)) := by
    have h1mη_ne : (1 - η 1) ≠ 0 := (sub_pos.mpr hη₀_lt).ne'
    have hη_sq' : (η 1) * (1 - η 1) = (α 1) ^ 2 := hη_quad
    field_simp [h1mη_ne]; nlinarith [hη_sq']
  rw [hrew_lhs, show θ 1 * ((1 + η 1 * 1) / 2) * (1 / 10000) =
    θ 1 * (((1 + η 1) / 2) * (1 / 10000)) by ring]
  refine mul_lt_mul_of_pos_left ?_ hθ1_pos
  have h1 : α 1 * (811801 / 200000000) = 811801 / 20000000000 := by dsimp only [α]; norm_num
  have h2 : (1 - 2 * η 1) / 2 > 998 / 2000 := by dsimp only [η]; linarith
  have h3 : (1 + η 1) / 2 < 1 := by dsimp only [η]; linarith
  nlinarith

/-- **Erratum 3 counterexample (`\label{prop:3points}`, `\label{lem:Lip}`)**:
for the two-player strongly monotone globally `C¹` convex game on `[0, 1]²` with
`Jᵢ(x) = xᵢ²/2 + 500·max(-xᵢ, 0)²`, `W = completeConsensus (Fin 2)` (`σ = 0`), and initial
matrix `X₀ = ![![0, -1/100], ![-1/100, 0]] ∈ Ω_a`, all assumptions of `prop:3points` with local
Lipschitz condition `IsLipschitzGame Ω J (fun _ ↦ 1) (fun _ ↦ 0)` and the `th:main_str`
parameters (`α = 1/100`, `η = (1 - √(1 - 4α²))/2`, `λ = 1/(1 + ε)`, `θ t = (1 + ε)^t`) hold,
yet `X¹ = W * X₀ ∉ Ω_a` and the `prop:3points` inequality strictly fails at `k = 1`. -/
theorem erratum3_prop_3points_false :
    ∃ (Ω : Fin 2 → Set ℝ) (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i))
      (hconv : ∀ i, Convex ℝ (Ω i)) (J : Fin 2 → (Fin 2 → ℝ) → ℝ)
      (L_own L_other : Fin 2 → ℝ) (G : SimpleGraph (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ)
      (σ : ℝ) (α lam θ η : ℕ → ℝ) (X₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (xStar : EuclideanSpace ℝ (Fin 2)),
      IsConvexGame Ω J ∧ IsBoundedGame Ω ∧ IsLipschitzGame Ω J L_own L_other ∧
        GameTheory.IsStronglyMonotoneOperatorOn Set.univ 1 (pseudoGradient J) ∧
        GameTheory.IsStarStronglyMonotoneAt Set.univ 1 1 xStar (pseudoGradient J) ∧
        IsNashEquilibrium Ω J xStar ∧ xStar ∈ jointSet Ω ∧
        IsConnectedMixingMatrix G W ∧ IsSpectralContraction W σ ∧ σ < 1 ∧
        X₀ ∈ augActionSet Ω ∧
        (∀ t, 0 < α t ∧ 0 < lam t ∧ 0 < θ t ∧ 0 < η t ∧ η t < 1) ∧
        (∀ t ≥ 1, θ t * lipConst L_own L_other ^ 2 * α t ^ 2 * lam t ^ 2 ≤
          θ (t - 1) * η t * (1 - η (t - 1))) ∧
        (∀ t, θ (t + 1) * α (t + 1) * lam (t + 1) = θ t * α t) ∧
        admSeq Ω hne hclosed hconv J W α lam X₀ 1 ∉ augActionSet Ω ∧
        ∑ t ∈ Finset.Icc 1 1,
          (θ t * ((1 + η t * ‖1 - W‖ ^ 2) / 2) *
              ‖consensusMat (admSeq Ω hne hclosed hconv J W α lam X₀ t) -
                consensusLift xStar‖ ^ 2 +
            θ t * (((1 - η t) * σ ^ 2 + η t * (1 + ‖1 - W‖ ^ 2)) / 2) *
              ‖disagreementMat (admSeq Ω hne hclosed hconv J W α lam X₀ t)‖ ^ 2) <
        ∑ t ∈ Finset.Icc 1 1,
          (θ t * α t * inner ℝ (augPseudoGradient J
                (admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1)))
              (admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1) - consensusLift xStar) +
            (θ t * (1 - η t) / 2) *
              ‖admSeq Ω hne hclosed hconv J W α lam X₀ (t + 1) - consensusLift xStar‖ ^ 2) -
          lipConst L_own L_other ^ 2 * θ 1 * α 1 ^ 2 / (2 * (1 - η 1)) *
            ‖admSeq Ω hne hclosed hconv J W α lam X₀ (1 + 1) - consensusLift xStar‖ ^ 2 := by
  let hne : ∀ i : Fin 2, (erratum3Omega i).Nonempty := fun _ ↦ ⟨0, by simp [erratum3Omega]⟩
  let hclosed : ∀ i : Fin 2, IsClosed (erratum3Omega i) := fun _ ↦ isClosed_Icc
  let hconv : ∀ i : Fin 2, Convex ℝ (erratum3Omega i) := fun _ ↦ convex_Icc _ _
  let L_own : Fin 2 → ℝ := fun _ ↦ 1
  let L_other : Fin 2 → ℝ := fun _ ↦ 0
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.completeConsensus (Fin 2)
  let α₀ : ℝ := 1 / 100
  let rad : ℝ := Real.sqrt (1 - 4 * α₀ ^ 2)
  let η₀ : ℝ := (1 - rad) / 2
  let ε : ℝ := (α₀ - 2 * (1 - rad)) / (2 + (1 - rad))
  let α : ℕ → ℝ := fun _ ↦ α₀
  let η : ℕ → ℝ := fun _ ↦ η₀
  let lam : ℕ → ℝ := fun _ ↦ 1 / (1 + ε)
  let θ : ℕ → ℝ := fun t ↦ (1 + ε) ^ t
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -(1 / 100)], ![-(1 / 100), 0]]
  have hrad_sq : rad ^ 2 = 2499 / 2500 := by
    dsimp only [rad, α₀]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hrad_lt_one : rad < 1 := by
    dsimp only [rad, α₀]; rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hrad_gt : (999 / 1000 : ℝ) < rad := by
    dsimp only [rad, α₀]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hη₀_pos : 0 < η₀ := by dsimp only [η₀]; linarith
  have hη₀_lt : η₀ < 1 := by dsimp only [η₀]; linarith
  have hη₀_lt_small : η₀ < 1 / 2000 := by dsimp only [η₀]; linarith
  have hε_pos : 0 < ε := by dsimp only [ε, α₀]; exact div_pos (by linarith) (by linarith)
  have h1pε_pos : 0 < 1 + ε := by linarith
  have hL_eq : lipConst L_own L_other = 1 := by
    rw [lipConst_eq_sup' (by decide : 0 < 2)]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · simp [L_own, L_other]
    · exact (by simp [L_own, L_other] : (1 : ℝ) ≤ Real.sqrt (L_own 0 ^ 2 + L_other 0 ^ 2)).trans
        (Finset.le_sup' (fun i : Fin 2 ↦ Real.sqrt (L_own i ^ 2 + L_other i ^ 2))
          (Finset.mem_univ 0))
  have hη_quad : η₀ * (1 - η₀) = α₀ ^ 2 := by
    dsimp only [η₀]
    calc ((1 - rad) / 2) * (1 - (1 - rad) / 2) = (1 - rad ^ 2) / 4 := by ring
      _ = α₀ ^ 2 := by rw [hrad_sq]; norm_num [α₀]
  refine ⟨erratum3Omega, hne, hclosed, hconv, erratum3Cost, L_own, L_other,
    (⊤ : SimpleGraph (Fin 2)), W, 0, α, lam, θ, η, X₀, 0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hne, hclosed, hconv, fun i x ↦ by
      rw [erratum3Cost_update]; exact ⟨convexOn_erratum3Phi, contDiff_erratum3Phi⟩⟩
  · exact fun _ ↦ Metric.isBounded_Icc 0 1
  · refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun i x y₁ y₂ hy₁ hy₂ ↦ ?_, fun i y _ x₁ x₂ ↦ ?_⟩
    · rw [partialDeriv_erratum3Cost, partialDeriv_erratum3Cost]
      simp only [Function.update_self, max_eq_right (by linarith [hy₁.1] : -y₁ ≤ 0),
        max_eq_right (by linarith [hy₂.1] : -y₂ ≤ 0), mul_zero, sub_zero, L_own, one_mul, le_refl]
    · rw [partialDeriv_erratum3Cost, partialDeriv_erratum3Cost]
      simp only [Function.update_self, L_other, zero_mul, sub_self, abs_zero, le_refl]
  · intro x _ y _
    rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      one_mul]
    simp only [PiLp.sub_apply, pseudoGradient_apply, partialDeriv_erratum3Cost,
      RCLike.inner_apply, conj_trivial]
    have hmono : ∀ a b : ℝ, (a - b) ^ 2 ≤
        (a - b) * ((a - 1000 * max (-a) 0) - (b - 1000 * max (-b) 0)) := by
      intro a b
      have hmax : 0 ≤ (a - b) * (max (-b) 0 - max (-a) 0) := by
        rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
        · rw [max_eq_left (by linarith : 0 ≤ -a), max_eq_left (by linarith : 0 ≤ -b)]
          rw [show (a - b) * (-b - -a) = (a - b) ^ 2 by ring]; exact sq_nonneg _
        · rw [max_eq_left (by linarith : 0 ≤ -a), max_eq_right (by linarith : -b ≤ 0)]; nlinarith
        · rw [max_eq_right (by linarith : -a ≤ 0), max_eq_left (by linarith : 0 ≤ -b)]; nlinarith
        · rw [max_eq_right (by linarith : -a ≤ 0), max_eq_right (by linarith : -b ≤ 0)]; simp
      nlinarith
    exact add_le_add (hmono (x 0) (y 0)) (hmono (x 1) (y 1))
  · rw [GameTheory.isStarStronglyMonotoneAt_one_iff]; intro x _
    rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      one_mul]
    simp only [PiLp.sub_apply, PiLp.zero_apply, sub_zero, pseudoGradient_apply,
      partialDeriv_erratum3Cost, neg_zero, max_self, mul_zero, RCLike.inner_apply, conj_trivial]
    have h0 : ∀ a : ℝ, a ^ 2 ≤ a * (a - 1000 * max (-a) 0) := fun a ↦ by
      rcases le_total a 0 with ha | ha
      · rw [max_eq_left (by linarith : 0 ≤ -a)]; nlinarith
      · rw [max_eq_right (by linarith : -a ≤ 0), mul_zero, sub_zero, sq]
    exact add_le_add (h0 (x 0)) (h0 (x 1))
  · refine ⟨fun _ ↦ by simp [erratum3Omega], fun i y _ ↦ ?_⟩
    simp only [erratum3Cost, PiLp.zero_apply, Function.update_self, erratum3Phi,
      zero_pow two_ne_zero, zero_div, neg_zero, max_self, mul_zero, add_zero]
    positivity
  · intro i; simp [erratum3Omega]
  · exact isConnectedMixingMatrix_completeConsensus_two
  · exact isSpectralContraction_completeConsensus 2
  · exact zero_lt_one
  · intro i; fin_cases i <;> simp [X₀, erratum3Omega]
  · intro t
    exact ⟨by norm_num [α, α₀], div_pos one_pos h1pε_pos, pow_pos h1pε_pos t, hη₀_pos, hη₀_lt⟩
  · intro t ht
    rw [hL_eq, one_pow, mul_one, show t = (t - 1) + 1 from (Nat.sub_add_cancel ht).symm]
    dsimp only [α, η, θ, lam]; rw [pow_succ]
    calc (1 + ε) ^ (t - 1) * (1 + ε) * α₀ ^ 2 * (1 / (1 + ε)) ^ 2
        = (1 + ε) ^ (t - 1) * α₀ ^ 2 * (1 / (1 + ε)) := by field_simp [h1pε_pos.ne']
      _ ≤ (1 + ε) ^ (t - 1) * α₀ ^ 2 * 1 := by
          gcongr; exact div_le_one_of_le₀ (by linarith) h1pε_pos.le
      _ = (1 + ε) ^ (t - 1) * η₀ * (1 - η₀) := by rw [mul_one, ← hη_quad, mul_assoc]
  · intro t; dsimp only [θ, α, lam]; rw [pow_succ]; field_simp [h1pε_pos.ne']
  · have hX1 : admSeq erratum3Omega hne hclosed hconv erratum3Cost W α lam X₀ 1 0 0 =
        -(1 / 200 : ℝ) := by
      rw [admSeq_one, Matrix.mul_apply, Fin.sum_univ_two]
      simp [W, Matrix.completeConsensus_apply, X₀]; norm_num
    intro hmem; have h0 := (hmem 0).1; rw [hX1] at h0; norm_num at h0
  · exact erratum3_prop_3points_ineq hne hclosed hconv hη₀_lt hη₀_lt_small h1pε_pos hL_eq hη_quad

end Erratum3

end Proposition3Points

end Papers.arxiv_2507_11703
