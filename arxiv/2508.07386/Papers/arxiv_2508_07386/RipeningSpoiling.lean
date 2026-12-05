/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Sezik, Jacob Knight, Henry Alston,
   Connor Roberts, Thibault Bertrand, Gunnar Pruessner, Luca Cocconi, "Conditional splitting
   probabilities for hidden-state inference in drift-diffusive processes", arXiv:2508.07386,
   https://arxiv.org/abs/2508.07386, DOI: https://doi.org/10.1098/rspa.2025.0716. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Papers.arxiv_2508_07386.DecoupledSpectral

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Papers.arxiv_2508_07386.EllipticUniqueness

/-!
# Ripening--Spoiling Decoupled Hidden-State Splitting Probabilities

Formalization of the algebraic eigensystem, spectral formula, ODE/Robin boundary-value problem,
uniqueness, and marginalization in Section 3.1 (`\label{ss:rip_spoil}`, lines 287--316) of Sezik,
Knight, Alston, Roberts, Bertrand, Pruessner, and Cocconi,
*Conditional splitting probabilities for hidden-state inference in drift-diffusive processes*
(arXiv:2508.07386):

1. **Three-state irreversible chain (`U → R → S`)**: `RipeningState`, `ripeningForwardMatrix`,
   `ripeningBackwardMatrix`, and `isMarkovGenerator_ripeningBackwardMatrix_iff` with sharpness.
2. **Eigensystem & `r = s` degeneracy (`main.tex:300--308`)**: `ripeningEigval`, `ripeningLeftEig`,
   `ripeningRightEig`, eigenvector equations, biorthogonality and completeness on `ℕ` and `Fin 3`
   (`\eqref{eq:orhonormalandcomplete}`), and non-diagonalizability at `r = s ≠ 0`.
3. **Joint & conditional splitting probabilities (`\eqref{eq:joinprob_ripening}`)**:
   `ripeningJointSplit`, `ripeningDirichletJointSplit`, finite-sum and `χ_n` formulas, coupled
   backward Kolmogorov ODE + Robin BCs, $C^2$ uniqueness via
   `eq_zero_of_cooperative_elliptic_robin`, marginalization, exit normalization, and `κ = 0`
   collapse. Qualitative monotonicity, non-monotonicity, `D → 0⁺` factorization, and the Figure 1
   witness live in `RipeningSpoilingQualitative.lean`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2508_07386

/-! ### 1. State Space and Transition-Rate Matrices -/

/-- Discrete internal states of the irreversible ripening--spoiling chain `U → R → S`. -/
inductive RipeningState : Type
  | unripe
  | ripe
  | spoiled
  deriving DecidableEq, Repr

instance : Fintype RipeningState :=
  ⟨{.unripe, .ripe, .spoiled}, fun y ↦ by cases y <;> simp⟩

instance : MeasurableSpace RipeningState := ⊤

instance : DiscreteMeasurableSpace RipeningState := ⟨fun _ ↦ trivial⟩

instance : MeasurableSingletonClass RipeningState := ⟨fun _ ↦ trivial⟩

namespace RipeningState

lemma univ_eq : (Finset.univ : Finset RipeningState) = {.unripe, .ripe, .spoiled} := by rfl

@[simp] lemma card : Fintype.card RipeningState = 3 := by rfl

/-- Sum over `RipeningState` in `(unripe, ripe, spoiled)` order. -/
lemma sum_univ {M : Type*} [AddCommMonoid M] (f : RipeningState → M) :
    ∑ y : RipeningState, f y = f .unripe + f .ripe + f .spoiled := by
  rw [univ_eq, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

end RipeningState

private lemma sum_splitSide (f : SplitSide → ℝ) : ∑ s : SplitSide, f s = f .left + f .right := by
  have huniv : (Finset.univ : Finset SplitSide) = {.left, .right} := rfl
  rw [huniv, Finset.sum_pair (by decide)]

/-- Forward Fokker--Planck transition-rate matrix `[[-r, 0, 0], [r, -s, 0], [0, s, 0]]`. -/
def ripeningForwardMatrix (r s : ℝ) : Matrix RipeningState RipeningState ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | .unripe, .unripe => -r | .ripe, .unripe => r | .ripe, .ripe => -s | .spoiled, .ripe => s
    | _, _ => 0

lemma ripeningForwardMatrix_def (r s : ℝ) :
    ripeningForwardMatrix r s = Matrix.of fun i j ↦ match i, j with
      | .unripe, .unripe => -r | .ripe, .unripe => r | .ripe, .ripe => -s | .spoiled, .ripe => s
      | _, _ => 0 := by rfl

@[simp, grind =] lemma ripeningForwardMatrix_apply (r s : ℝ) (i j : RipeningState) :
    ripeningForwardMatrix r s i j = match i, j with
      | .unripe, .unripe => -r | .ripe, .unripe => r | .ripe, .ripe => -s | .spoiled, .ripe => s
      | _, _ => 0 := by rfl

/-- Backward Kolmogorov generator obtained as the transpose of `ripeningForwardMatrix`. -/
def ripeningBackwardMatrix (r s : ℝ) : Matrix RipeningState RipeningState ℝ :=
  (ripeningForwardMatrix r s).transpose

lemma ripeningBackwardMatrix_def (r s : ℝ) :
    ripeningBackwardMatrix r s = (ripeningForwardMatrix r s).transpose := by rfl

@[simp, grind =] lemma ripeningBackwardMatrix_apply (r s : ℝ) (i j : RipeningState) :
    ripeningBackwardMatrix r s i j = match i, j with
      | .unripe, .unripe => -r | .unripe, .ripe => r | .ripe, .ripe => -s | .ripe, .spoiled => s
      | _, _ => 0 := by cases i <;> cases j <;> rfl

/-- Exact characterization: `ripeningBackwardMatrix r s` is a Markov generator iff `0 ≤ r ∧ 0 ≤ s`.
-/
theorem isMarkovGenerator_ripeningBackwardMatrix_iff (r s : ℝ) :
    (ripeningBackwardMatrix r s).IsMarkovGenerator ↔ 0 ≤ r ∧ 0 ≤ s := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  constructor
  · intro ⟨hoff, _⟩
    exact ⟨by simpa using hoff (i := .unripe) (j := .ripe) (by decide),
      by simpa using hoff (i := .ripe) (j := .spoiled) (by decide)⟩
  · intro ⟨hr, hs⟩
    exact ⟨fun i j hij ↦ by cases i <;> cases j <;> simp_all,
      fun i ↦ by cases i <;> simp [RipeningState.sum_univ]⟩

/-- Nonnegative rates `0 ≤ r, 0 ≤ s` yield a Markov generator `ripeningBackwardMatrix r s`. -/
theorem isMarkovGenerator_ripeningBackwardMatrix {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (ripeningBackwardMatrix r s).IsMarkovGenerator :=
  (isMarkovGenerator_ripeningBackwardMatrix_iff r s).mpr ⟨hr, hs⟩

/-- Negative sharpness: if `r < 0` or `s < 0`, `ripeningBackwardMatrix r s` is not a generator. -/
theorem not_isMarkovGenerator_ripeningBackwardMatrix_of_neg {r s : ℝ} (h : r < 0 ∨ s < 0) :
    ¬ (ripeningBackwardMatrix r s).IsMarkovGenerator := by
  rw [isMarkovGenerator_ripeningBackwardMatrix_iff]
  rcases h with hr | hs <;> intro ⟨hr0, hs0⟩ <;> linarith

/-! ### 2. Eigensystem, Biorthogonality, Completeness, and `r = s` Degeneracy -/

/-- Eigenvalues `0, r, s` embedded into `ℕ` with positive tail `r + s + (n + 1)` for `n ≥ 3`. -/
def ripeningEigval (r s : ℝ) : ℕ → ℝ
  | 0 => 0 | 1 => r | 2 => s | n + 3 => r + s + ((n : ℝ) + 1)

lemma ripeningEigval_def (r s : ℝ) :
    ripeningEigval r s = fun n ↦ match n with
      | 0 => 0 | 1 => r | 2 => s | k + 3 => r + s + ((k : ℝ) + 1) := by
  funext n; rcases n with _ | _ | _ | k <;> rfl

@[simp, grind =] lemma ripeningEigval_zero (r s : ℝ) : ripeningEigval r s 0 = 0 := by rfl
@[simp, grind =] lemma ripeningEigval_one (r s : ℝ) : ripeningEigval r s 1 = r := by rfl
@[simp, grind =] lemma ripeningEigval_two (r s : ℝ) : ripeningEigval r s 2 = s := by rfl
@[simp, grind =] lemma ripeningEigval_add_three (r s : ℝ) (n : ℕ) :
    ripeningEigval r s (n + 3) = r + s + ((n : ℝ) + 1) := by rfl

lemma ripeningEigval_nonneg {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (n : ℕ) :
    0 ≤ ripeningEigval r s n := by
  match n with
  | 0 => exact le_rfl
  | 1 => exact hr
  | 2 => exact hs
  | _ + 3 => rw [ripeningEigval_add_three]; positivity

lemma ripeningEigval_succ_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (n : ℕ) :
    0 < ripeningEigval r s (n + 1) := by
  match n with
  | 0 => exact hr
  | 1 => exact hs
  | _ + 2 => rw [ripeningEigval_add_three]; positivity

/-- Forward eigenvectors `ũ_n` of `ripeningForwardMatrix`, vanishing for `n ≥ 3`. -/
def ripeningLeftEig (r s : ℝ) : ℕ → RipeningState → ℝ
  | 0, .unripe => 0 | 0, .ripe => 0 | 0, .spoiled => 1
  | 1, .unripe => s - r | 1, .ripe => r | 1, .spoiled => -s
  | 2, .unripe => 0 | 2, .ripe => -1 | 2, .spoiled => 1
  | _ + 3, _ => 0

lemma ripeningLeftEig_def (r s : ℝ) :
    ripeningLeftEig r s = fun n y ↦ match n, y with
      | 0, .spoiled => 1 | 1, .unripe => s - r | 1, .ripe => r | 1, .spoiled => -s
      | 2, .ripe => -1 | 2, .spoiled => 1 | _, _ => 0 := by
  funext n y; rcases n with _ | _ | _ | n <;> cases y <;> rfl

@[simp, grind =] lemma ripeningLeftEig_zero (r s : ℝ) (y : RipeningState) :
    ripeningLeftEig r s 0 y = match y with | .spoiled => 1 | _ => 0 := by cases y <;> rfl
@[simp, grind =] lemma ripeningLeftEig_one (r s : ℝ) (y : RipeningState) :
    ripeningLeftEig r s 1 y = match y with | .unripe => s - r | .ripe => r | .spoiled => -s := by
  cases y <;> rfl
@[simp, grind =] lemma ripeningLeftEig_two (r s : ℝ) (y : RipeningState) :
    ripeningLeftEig r s 2 y = match y with | .unripe => 0 | .ripe => -1 | .spoiled => 1 := by
  cases y <;> rfl
@[simp, grind =] lemma ripeningLeftEig_add_three (r s : ℝ) (n : ℕ) (y : RipeningState) :
    ripeningLeftEig r s (n + 3) y = 0 := by rfl

lemma ripeningLeftEig_zero_eq_ite (r s : ℝ) (y : RipeningState) :
    ripeningLeftEig r s 0 y = if y = .spoiled then 1 else 0 := by cases y <;> rfl

/-- Backward eigenvectors `u_n` of `ripeningBackwardMatrix`, vanishing for `n ≥ 3`. -/
def ripeningRightEig (r s : ℝ) : ℕ → RipeningState → ℝ
  | 0, _ => 1
  | 1, .unripe => 1 / (s - r) | 1, .ripe => 0 | 1, .spoiled => 0
  | 2, .unripe => -r / (r - s) | 2, .ripe => -1 | 2, .spoiled => 0
  | _ + 3, _ => 0

lemma ripeningRightEig_def (r s : ℝ) :
    ripeningRightEig r s = fun n y ↦ match n, y with
      | 0, _ => 1 | 1, .unripe => 1 / (s - r) | 2, .unripe => -r / (r - s) | 2, .ripe => -1
      | _, _ => 0 := by
  funext n y; rcases n with _ | _ | _ | n <;> cases y <;> rfl

@[simp, grind =] lemma ripeningRightEig_zero (r s : ℝ) (y : RipeningState) :
    ripeningRightEig r s 0 y = 1 := by rfl
@[simp, grind =] lemma ripeningRightEig_one (r s : ℝ) (y : RipeningState) :
    ripeningRightEig r s 1 y = match y with | .unripe => 1 / (s - r) | _ => 0 := by
  cases y <;> rfl
@[simp, grind =] lemma ripeningRightEig_two (r s : ℝ) (y : RipeningState) :
    ripeningRightEig r s 2 y = match y with
      | .unripe => -r / (r - s) | .ripe => -1 | .spoiled => 0 := by cases y <;> rfl
@[simp, grind =] lemma ripeningRightEig_add_three (r s : ℝ) (n : ℕ) (y : RipeningState) :
    ripeningRightEig r s (n + 3) y = 0 := by rfl

/-- Forward eigenvector equation `L_F ũ_n = -λ_n ũ_n` for all `n : ℕ`. -/
theorem ripeningForwardMatrix_mulVec_leftEig (r s : ℝ) (n : ℕ) :
    ripeningForwardMatrix r s *ᵥ ripeningLeftEig r s n =
      -(ripeningEigval r s n) • ripeningLeftEig r s n := by
  ext y
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, RipeningState.sum_univ]
  match n with
  | 0 => cases y <;> simp only [ripeningForwardMatrix_apply, ripeningLeftEig_zero,
      ripeningEigval_zero] <;> ring
  | 1 => cases y <;> simp only [ripeningForwardMatrix_apply, ripeningLeftEig_one,
      ripeningEigval_one] <;> ring
  | 2 => cases y <;> simp only [ripeningForwardMatrix_apply, ripeningLeftEig_two,
      ripeningEigval_two] <;> ring
  | _ + 3 => cases y <;> simp only [ripeningForwardMatrix_apply,
      ripeningLeftEig_add_three] <;> ring

/-- Backward eigenvector equation `L_B u_n = -λ_n u_n` for `r ≠ s`. -/
theorem ripeningBackwardMatrix_mulVec_rightEig {r s : ℝ} (hrs : r ≠ s) (n : ℕ) :
    ripeningBackwardMatrix r s *ᵥ ripeningRightEig r s n =
      -(ripeningEigval r s n) • ripeningRightEig r s n := by
  have hrs0 : r - s ≠ 0 := sub_ne_zero.mpr hrs
  ext y
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, RipeningState.sum_univ]
  match n with
  | 0 => cases y <;> simp only [ripeningBackwardMatrix_apply, ripeningRightEig_zero,
      ripeningEigval_zero] <;> ring
  | 1 => cases y <;> simp only [ripeningBackwardMatrix_apply, ripeningRightEig_one,
      ripeningEigval_one] <;> ring
  | 2 => cases y <;> simp only [ripeningBackwardMatrix_apply, ripeningRightEig_two,
      ripeningEigval_two] <;> field_simp [hrs0] <;> ring
  | _ + 3 => cases y <;> simp only [ripeningBackwardMatrix_apply,
      ripeningRightEig_add_three] <;> ring

/-- Biorthogonality of forward and backward eigenmodes for `r ≠ s` and `n, m < 3`. -/
theorem ripening_biorthogonal {r s : ℝ} (hrs : r ≠ s) {n m : ℕ} (hn : n < 3) (hm : m < 3) :
    ∑ y : RipeningState, ripeningLeftEig r s n y * ripeningRightEig r s m y =
      if n = m then 1 else 0 := by
  have hsr : s - r ≠ 0 := sub_ne_zero.mpr hrs.symm
  have hrs0 : r - s ≠ 0 := sub_ne_zero.mpr hrs
  rw [RipeningState.sum_univ]
  interval_cases n <;> interval_cases m <;>
    simp only [ripeningLeftEig_zero, ripeningLeftEig_one, ripeningLeftEig_two,
      ripeningRightEig_zero, ripeningRightEig_one, ripeningRightEig_two, ↓reduceIte,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff] <;>
    field_simp [hsr, hrs0] <;> ring

/-- Biorthogonality of forward and backward eigenmodes indexed on `Fin 3`. -/
theorem ripening_biorthogonal_fin {r s : ℝ} (hrs : r ≠ s) (n m : Fin 3) :
    ∑ y : RipeningState, ripeningLeftEig r s n.val y * ripeningRightEig r s m.val y =
      if n = m then 1 else 0 := by
  simpa [Fin.ext_iff] using ripening_biorthogonal hrs n.isLt m.isLt

/-- Component sum of left eigenmodes: `∑ y, ũ_n(y) = δ_{n, 0}` for all `r, s, n`. -/
theorem sum_ripeningLeftEig (r s : ℝ) (n : ℕ) :
    ∑ y : RipeningState, ripeningLeftEig r s n y = if n = 0 then 1 else 0 := by
  rw [RipeningState.sum_univ]
  match n with
  | 0 => simp only [ripeningLeftEig_zero, ↓reduceIte]; ring
  | 1 => simp only [ripeningLeftEig_one, one_ne_zero, ↓reduceIte]; ring
  | 2 => simp only [ripeningLeftEig_two, OfNat.ofNat_ne_zero, ↓reduceIte]; ring
  | _ + 3 => simp only [ripeningLeftEig_add_three, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
      and_false, ↓reduceIte]; ring

/-- Completeness of the three-mode eigensystem for `r ≠ s`. -/
theorem ripening_completeness {r s : ℝ} (hrs : r ≠ s) (y y' : RipeningState) :
    ∑ n ∈ Finset.range 3, ripeningLeftEig r s n y * ripeningRightEig r s n y' =
      if y = y' then 1 else 0 := by
  have hsr : s - r ≠ 0 := sub_ne_zero.mpr hrs.symm
  have hrs0 : r - s ≠ 0 := sub_ne_zero.mpr hrs
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  cases y <;> cases y' <;>
    simp only [ripeningLeftEig_zero, ripeningLeftEig_one, ripeningLeftEig_two,
      ripeningRightEig_zero, ripeningRightEig_one, ripeningRightEig_two, ↓reduceIte,
      reduceCtorEq] <;>
    field_simp [hsr, hrs0] <;> ring

/-- Completeness of the three-mode eigensystem indexed on `Fin 3`. -/
theorem ripening_completeness_fin {r s : ℝ} (hrs : r ≠ s) (y y' : RipeningState) :
    ∑ n : Fin 3, ripeningLeftEig r s n.val y * ripeningRightEig r s n.val y' =
      if y = y' then 1 else 0 := by
  simpa [Fin.sum_univ_three, Finset.sum_range_succ] using ripening_completeness hrs y y'

/-- Degeneracy at `r = s ≠ 0`: the `-r` eigenspace of `ripeningForwardMatrix r r` is 1-dimensional,
spanned by `(0, -1, 1)`. -/
theorem ripeningForwardMatrix_degenerate_eigenspace {r : ℝ} (hr : r ≠ 0)
    {v : RipeningState → ℝ} (hv : ripeningForwardMatrix r r *ᵥ v = (-r) • v) :
    v = (-v .ripe) • ripeningLeftEig r r 2 := by
  have hR := congrFun hv .ripe; have hS := congrFun hv .spoiled
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, RipeningState.sum_univ,
    ripeningForwardMatrix_apply, zero_mul, add_zero, zero_add] at hR hS
  have hU0 : v .unripe = 0 := mul_left_cancel₀ hr (by linarith)
  have hS_eq : v .spoiled = -v .ripe := mul_left_cancel₀ hr (by linarith)
  ext y; cases y <;> simp [hU0, hS_eq]

/-- When `r = s ≠ 0`, every eigenvector of `ripeningForwardMatrix r r` vanishes on `unripe`. -/
theorem ripeningForwardMatrix_eigenvector_unripe_eq_zero_of_eq {r μ : ℝ} (hr : r ≠ 0)
    {v : RipeningState → ℝ} (hv : ripeningForwardMatrix r r *ᵥ v = μ • v) :
    v .unripe = 0 := by
  have hU := congrFun hv .unripe; have hR := congrFun hv .ripe
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, RipeningState.sum_univ,
    ripeningForwardMatrix_apply, zero_mul, add_zero] at hU hR
  by_cases hvu : v .unripe = 0
  · exact hvu
  · have hμ : μ = -r := mul_right_cancel₀ hvu (by linarith)
    rw [hμ] at hR; exact mul_left_cancel₀ hr (by linarith)

/-- Non-diagonalizability at `r = s ≠ 0`: eigenvectors of `ripeningForwardMatrix r r` do not span
`RipeningState → ℝ`. -/
theorem ripeningForwardMatrix_eigenvectors_not_span_of_eq {r : ℝ} (hr : r ≠ 0) :
    ¬ ∀ w : RipeningState → ℝ, w ∈ Submodule.span ℝ
      {v : RipeningState → ℝ | ∃ μ : ℝ, ripeningForwardMatrix r r *ᵥ v = μ • v} := by
  intro hspan
  let eU : RipeningState → ℝ := fun y ↦ if y = .unripe then 1 else 0
  have hsub : Submodule.span ℝ
      {v : RipeningState → ℝ | ∃ μ : ℝ, ripeningForwardMatrix r r *ᵥ v = μ • v} ≤
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : RipeningState ↦ ℝ) .unripe) := by
    rw [Submodule.span_le]; rintro v ⟨μ, hv⟩
    exact ripeningForwardMatrix_eigenvector_unripe_eq_zero_of_eq hr hv
  have h0 : eU .unripe = 0 := hsub (hspan eU)
  simp [eU] at h0

/-- Non-diagonalizability of `ripeningBackwardMatrix r r` at `r ≠ 0`: every eigenvector satisfies
`u .ripe = u .spoiled`, so eigenvectors do not span `RipeningState → ℝ`. -/
theorem ripeningBackwardMatrix_eigenvectors_not_span_of_eq {r : ℝ} (hr : r ≠ 0) :
    ¬ ∀ w : RipeningState → ℝ, w ∈ Submodule.span ℝ
      {u : RipeningState → ℝ | ∃ μ : ℝ, ripeningBackwardMatrix r r *ᵥ u = μ • u} := by
  intro hspan
  let f : (RipeningState → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj .ripe - LinearMap.proj .spoiled
  have hsub : Submodule.span ℝ
      {u : RipeningState → ℝ | ∃ μ : ℝ, ripeningBackwardMatrix r r *ᵥ u = μ • u} ≤
      LinearMap.ker f := by
    rw [Submodule.span_le]; rintro u ⟨μ, hu⟩
    have hU := congrFun hu .unripe; have hR := congrFun hu .ripe; have hS := congrFun hu .spoiled
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, RipeningState.sum_univ,
      ripeningBackwardMatrix_apply, zero_mul, add_zero, zero_add] at hU hR hS
    change u .ripe - u .spoiled = 0
    by_cases hμ : μ = 0
    · rw [hμ, zero_mul] at hR
      exact (mul_eq_zero.mp (by linarith : r * (u .ripe - u .spoiled) = 0)).resolve_left hr
    · have huS : u .spoiled = 0 := (mul_eq_zero.mp hS.symm).resolve_left hμ
      rw [huS, mul_zero, add_zero] at hR
      by_cases huR : u .ripe = 0
      · rw [huR, huS, sub_zero]
      · have hμr : μ = -r := mul_right_cancel₀ huR (by linarith)
        rw [hμr] at hU
        exact absurd ((mul_eq_zero.mp (by linarith : r * u .ripe = 0)).resolve_left hr) huR
  let eR : RipeningState → ℝ := fun y ↦ if y = .ripe then 1 else 0
  have h0 : f eR = 0 := hsub (hspan eR)
  simp [f, eR] at h0

/-! ### 3. Joint Splitting, ODE, Boundary Conditions, Uniqueness, and Marginalization -/

/-- Dimensionless decay parameter `χ_n^{(Y)} = L \sqrt{λ_n / D}` (`main.tex:315`). -/
def ripeningChi (D L r s : ℝ) (n : ℕ) : ℝ := L * Real.sqrt (ripeningEigval r s n / D)
lemma ripeningChi_def (D L r s : ℝ) :
    ripeningChi D L r s = fun n ↦ L * Real.sqrt (ripeningEigval r s n / D) := by rfl
@[simp, grind =] lemma ripeningChi_apply (D L r s : ℝ) (n : ℕ) :
    ripeningChi D L r s n = L * Real.sqrt (ripeningEigval r s n / D) := by rfl

/-- Partially permeable Robin joint splitting probability `Π(x_exit, y_exit | x, y)` for the
ripening--spoiling process (`\label{eq:joinprob_ripening}`). -/
def ripeningJointSplit (D L kappa r s : ℝ)
    (side : SplitSide) (y_exit : RipeningState) (x : ℝ) (y : RipeningState) : ℝ :=
  spectralRobinJointSplit D L kappa (ripeningEigval r s) (ripeningLeftEig r s)
    (ripeningRightEig r s) side y_exit x y

lemma ripeningJointSplit_def (D L kappa r s : ℝ) :
    ripeningJointSplit D L kappa r s =
      spectralRobinJointSplit D L kappa (ripeningEigval r s) (ripeningLeftEig r s)
        (ripeningRightEig r s) := by rfl

/-- Fully permeable Dirichlet joint splitting probability (`κ → ∞` limit). -/
def ripeningDirichletJointSplit (D L r s : ℝ)
    (side : SplitSide) (y_exit : RipeningState) (x : ℝ) (y : RipeningState) : ℝ :=
  spectralDirichletJointSplit D L (ripeningEigval r s) (ripeningLeftEig r s)
    (ripeningRightEig r s) side y_exit x y

lemma ripeningDirichletJointSplit_def (D L r s : ℝ) :
    ripeningDirichletJointSplit D L r s =
      spectralDirichletJointSplit D L (ripeningEigval r s) (ripeningLeftEig r s)
        (ripeningRightEig r s) := by rfl

private lemma ripening_tsum_eq_sum_range_three (r s : ℝ) (y_exit y : RipeningState)
    (m : ℕ → ℝ) :
    (∑' n : ℕ, ripeningLeftEig r s n y_exit * ripeningRightEig r s n y * m n) =
      ∑ n ∈ Finset.range 3, ripeningLeftEig r s n y_exit * ripeningRightEig r s n y * m n := by
  refine tsum_eq_sum fun n hn ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by simpa [Finset.mem_range] using hn : 3 ≤ n)
  simp

/-- Finite 3-mode expansion of `Papers.«arxiv-2508.07386».ripeningJointSplit`. -/
theorem ripeningJointSplit_eq_sum_range_three (D L kappa r s : ℝ)
    (side : SplitSide) (y_exit : RipeningState) (x : ℝ) (y : RipeningState) :
    ripeningJointSplit D L kappa r s side y_exit x y =
      ∑ n ∈ Finset.range 3,
        ripeningLeftEig r s n y_exit * ripeningRightEig r s n y *
          decoupledRobinMode D L kappa (ripeningEigval r s n) side x :=
  ripening_tsum_eq_sum_range_three r s y_exit y _

/-- Finite 3-mode expansion of `Papers.«arxiv-2508.07386».ripeningDirichletJointSplit`. -/
theorem ripeningDirichletJointSplit_eq_sum_range_three (D L r s : ℝ)
    (side : SplitSide) (y_exit : RipeningState) (x : ℝ) (y : RipeningState) :
    ripeningDirichletJointSplit D L r s side y_exit x y =
      ∑ n ∈ Finset.range 3,
        ripeningLeftEig r s n y_exit * ripeningRightEig r s n y *
          decoupledDirichletMode D L (ripeningEigval r s n) side x :=
  ripening_tsum_eq_sum_range_three r s y_exit y _

private lemma ripening_ripe_unripe_two_mode (r s : ℝ) (m : ℝ → ℝ) :
    (∑ n ∈ Finset.range 3,
      ripeningLeftEig r s n .ripe * ripeningRightEig r s n .unripe * m (ripeningEigval r s n)) =
      r / (s - r) * (m r - m s) := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    ripeningLeftEig_zero, ripeningRightEig_zero, ripeningLeftEig_one, ripeningRightEig_one,
    ripeningLeftEig_two, ripeningRightEig_two, ripeningEigval_one, ripeningEigval_two, zero_mul]
  rw [show (-1 : ℝ) * (-r / (r - s)) = -(r / (s - r)) by
    rw [show r - s = -(s - r) by ring, neg_div_neg_eq]; ring]; ring

/-- Simplified two-mode difference formula for `Π(-L / 2, R | x, U)`:
`r / (s - r) * (mode(r) - mode(s))`. -/
theorem ripeningJointSplit_left_ripe_unripe_eq (D L kappa r s x : ℝ) :
    ripeningJointSplit D L kappa r s .left .ripe x .unripe =
      r / (s - r) *
        (decoupledRobinMode D L kappa r .left x - decoupledRobinMode D L kappa s .left x) := by
  rw [ripeningJointSplit_eq_sum_range_three]
  exact ripening_ripe_unripe_two_mode r s (fun lam ↦ decoupledRobinMode D L kappa lam .left x)

/-- Dirichlet two-mode difference formula for `Π(-L / 2, R | x, U)` (`κ → ∞`). -/
theorem ripeningDirichletJointSplit_left_ripe_unripe_eq (D L r s x : ℝ) :
    ripeningDirichletJointSplit D L r s .left .ripe x .unripe =
      r / (s - r) *
        (decoupledDirichletMode D L r .left x - decoupledDirichletMode D L s .left x) := by
  rw [ripeningDirichletJointSplit_eq_sum_range_three]
  exact ripening_ripe_unripe_two_mode r s (fun lam ↦ decoupledDirichletMode D L lam .left x)

/-- Exact paper formula `\eqref{eq:joinprob_ripening}` (`main.tex:311-315`) for
`Π(-L / 2, R | x, U)` in terms of `χ_n = L \sqrt{λ_n / D}`. -/
theorem ripeningJointSplit_left_ripe_unripe_eq_chi_sum {D L kappa r s : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hs : 0 < s) (x : ℝ) :
    ripeningJointSplit D L kappa r s .left .ripe x .unripe =
      ∑ n ∈ Finset.range 3,
        ripeningLeftEig r s n .ripe * ripeningRightEig r s n .unripe *
          (kappa * Real.sinh (ripeningChi D L r s n * (1 / 2 - x / L)) +
            ripeningChi D L r s n / L * Real.cosh (ripeningChi D L r s n * (1 / 2 - x / L))) /
          (kappa * Real.sinh (ripeningChi D L r s n) +
            ripeningChi D L r s n / L * Real.cosh (ripeningChi D L r s n)) := by
  have hmode : ∀ {lam : ℝ}, 0 < lam →
      decoupledRobinMode D L kappa lam .left x =
        (kappa * Real.sinh (L * Real.sqrt (lam / D) * (1 / 2 - x / L)) +
          L * Real.sqrt (lam / D) / L * Real.cosh (L * Real.sqrt (lam / D) * (1 / 2 - x / L))) /
        (kappa * Real.sinh (L * Real.sqrt (lam / D)) +
          L * Real.sqrt (lam / D) / L * Real.cosh (L * Real.sqrt (lam / D))) := fun {lam} hlam ↦ by
    rw [decoupledRobinMode_of_pos hlam]; dsimp only
    rw [mul_div_cancel_left₀ _ hL.ne',
      show L * Real.sqrt (lam / D) * (1 / 2 - x / L) = Real.sqrt (lam / D) * (L / 2 - x) by
        field_simp [hL.ne'],
      show L * Real.sqrt (lam / D) = Real.sqrt (lam / D) * L by ring]
    congr 1 <;> ring
  rw [ripeningJointSplit_eq_sum_range_three]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn3 : n < 3 := Finset.mem_range.mp hn
  interval_cases n
  · simp
  · simp only [ripeningChi_apply, ripeningEigval_one, hmode hr, mul_div_assoc]
  · simp only [ripeningChi_apply, ripeningEigval_two, hmode hs, mul_div_assoc]

/-- Fully permeable limit `κ → ∞` recovering `ripeningDirichletJointSplit`. -/
theorem tendsto_ripeningJointSplit_dirichlet {D L r s : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (side : SplitSide) (y_exit : RipeningState)
    {x : ℝ} (hx : x ∈ Icc (-L / 2) (L / 2)) (y : RipeningState) :
    Tendsto (fun kappa ↦ ripeningJointSplit D L kappa r s side y_exit x y) atTop
      (𝓝 (ripeningDirichletJointSplit D L r s side y_exit x y)) := by
  refine tendsto_spectralRobinJointSplit_dirichlet hD hL (ripeningEigval_nonneg hr hs)
    side y_exit hx y (M := fun n ↦ if n < 3 then |ripeningLeftEig r s n y_exit *
      ripeningRightEig r s n y| else 0) (fun n ↦ ?_)
    (summable_of_ne_finset_zero (s := Finset.range 3) fun n hn ↦ by
      simp [Finset.mem_range.not.mp hn])
  split_ifs with h
  · exact le_rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt h); simp

/-- $C^2$ smoothness of `Papers.«arxiv-2508.07386».ripeningJointSplit` in `x`. -/
theorem contDiff_ripeningJointSplit (D L kappa r s : ℝ)
    (side : SplitSide) (y_exit y : RipeningState) :
    ContDiff ℝ 2 (fun x ↦ ripeningJointSplit D L kappa r s side y_exit x y) := by
  rw [show (fun x ↦ ripeningJointSplit D L kappa r s side y_exit x y) = fun x ↦
      ∑ n ∈ Finset.range 3, ripeningLeftEig r s n y_exit * ripeningRightEig r s n y *
        decoupledRobinMode D L kappa (ripeningEigval r s n) side x from
    funext fun x ↦ ripeningJointSplit_eq_sum_range_three D L kappa r s side y_exit x y]
  exact ContDiff.sum fun n _ ↦ contDiff_const.mul (contDiff_decoupledRobinMode ..)

/-- $C^2$ smoothness of `Papers.«arxiv-2508.07386».ripeningDirichletJointSplit` in `x`. -/
theorem contDiff_ripeningDirichletJointSplit (D L r s : ℝ)
    (side : SplitSide) (y_exit y : RipeningState) :
    ContDiff ℝ 2 (fun x ↦ ripeningDirichletJointSplit D L r s side y_exit x y) := by
  rw [show (fun x ↦ ripeningDirichletJointSplit D L r s side y_exit x y) = fun x ↦
      ∑ n ∈ Finset.range 3, ripeningLeftEig r s n y_exit * ripeningRightEig r s n y *
        decoupledDirichletMode D L (ripeningEigval r s n) side x from
    funext fun x ↦ ripeningDirichletJointSplit_eq_sum_range_three D L r s side y_exit x y]
  exact ContDiff.sum fun n _ ↦ contDiff_const.mul (contDiff_decoupledDirichletMode ..)

private lemma deriv_sum_const_mul {ι : Type*} (S : Finset ι) (c : ι → ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, ContDiff ℝ 2 (f i)) (x : ℝ) :
    deriv (fun z ↦ ∑ i ∈ S, c i * f i z) x = ∑ i ∈ S, c i * deriv (f i) x :=
  (HasDerivAt.fun_sum fun i hi ↦
    ((hf i hi).differentiable (by decide) x).hasDerivAt.const_mul _).deriv

private lemma deriv2_sum_const_mul {ι : Type*} (S : Finset ι) (c : ι → ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, ContDiff ℝ 2 (f i)) (x : ℝ) :
    deriv (deriv (fun z ↦ ∑ i ∈ S, c i * f i z)) x = ∑ i ∈ S, c i * deriv (deriv (f i)) x := by
  rw [show deriv (fun z ↦ ∑ i ∈ S, c i * f i z) = fun z ↦ ∑ i ∈ S, c i * deriv (f i) z from
    funext fun z ↦ deriv_sum_const_mul S c f hf z]
  exact (HasDerivAt.fun_sum fun i hi ↦
    ((hf i hi).differentiable_deriv_two x).hasDerivAt.const_mul _).deriv

/-- Coupled stationary Kolmogorov backward ODE (`\label{eq:stat_kolm_back}`) for
`Papers.«arxiv-2508.07386».ripeningJointSplit`. -/
theorem ripeningJointSplit_ode {D L kappa r s : ℝ} (hD : 0 < D) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrs : r ≠ s) (side : SplitSide) (y_exit : RipeningState) (x : ℝ) (y : RipeningState) :
    D * deriv (deriv (fun z ↦ ripeningJointSplit D L kappa r s side y_exit z y)) x +
      ∑ y' : RipeningState,
        ripeningBackwardMatrix r s y y' *
          ripeningJointSplit D L kappa r s side y_exit x y' = 0 := by
  simp_rw [ripeningJointSplit_eq_sum_range_three]
  rw [deriv2_sum_const_mul _ _ _ (fun n _ ↦ contDiff_decoupledRobinMode D L kappa _ side),
    Finset.mul_sum]
  have hmat : ∑ y' : RipeningState, ripeningBackwardMatrix r s y y' *
        (∑ n ∈ Finset.range 3, ripeningLeftEig r s n y_exit * ripeningRightEig r s n y' *
          decoupledRobinMode D L kappa (ripeningEigval r s n) side x) =
      ∑ n ∈ Finset.range 3, -(ripeningLeftEig r s n y_exit * ripeningRightEig r s n y *
        (ripeningEigval r s n * decoupledRobinMode D L kappa (ripeningEigval r s n) side x)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have heig := congrFun (ripeningBackwardMatrix_mulVec_rightEig hrs n) y
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
    calc ∑ y' : RipeningState, ripeningBackwardMatrix r s y y' *
            (ripeningLeftEig r s n y_exit * ripeningRightEig r s n y' *
              decoupledRobinMode D L kappa (ripeningEigval r s n) side x)
        = ripeningLeftEig r s n y_exit *
            (∑ y' : RipeningState, ripeningBackwardMatrix r s y y' * ripeningRightEig r s n y') *
            decoupledRobinMode D L kappa (ripeningEigval r s n) side x := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [heig]; ring
  rw [hmat, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hm := decoupledRobinMode_ode (L := L) (kappa := kappa) hD
    (ripeningEigval_nonneg hr hs n) side x
  linear_combination (ripeningLeftEig r s n y_exit * ripeningRightEig r s n y) * hm

/-- Partially permeable Robin boundary conditions (`IsRobinSplitBC`) for `ripeningJointSplit`
with target `δ_{y_exit, y}`. -/
theorem isRobinSplitBC_ripeningJointSplit {D L kappa r s : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hkappa : 0 ≤ kappa) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r ≠ s) (y_exit y : RipeningState) :
    IsRobinSplitBC (-L / 2) (L / 2) kappa (if y_exit = y then 1 else 0)
      (fun side x ↦ ripeningJointSplit D L kappa r s side y_exit x y) := by
  rw [isRobinSplitBC_iff]
  have hbc : ∀ n, IsRobinSplitBC (-L / 2) (L / 2) kappa 1
      (fun side x ↦ decoupledRobinMode D L kappa (ripeningEigval r s n) side x) := fun n ↦
    isRobinSplitBC_decoupledRobinMode hD hL hkappa (ripeningEigval_nonneg hr hs n)
  have hcomp := ripening_completeness hrs y_exit y
  have hd (side : SplitSide) :
      deriv (fun z ↦ ripeningJointSplit D L kappa r s side y_exit z y) (L / 2) =
        ∑ n ∈ Finset.range 3, ripeningLeftEig r s n y_exit * ripeningRightEig r s n y *
          deriv (decoupledRobinMode D L kappa (ripeningEigval r s n) side) (L / 2) := by
    simp_rw [ripeningJointSplit_eq_sum_range_three]
    exact deriv_sum_const_mul _ _ _ (fun n _ ↦ contDiff_decoupledRobinMode D L kappa _ side) (L / 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ripeningJointSplit_eq_sum_range_three]
    calc _ = ∑ n ∈ Finset.range 3, ripeningLeftEig r s n y_exit * ripeningRightEig r s n y :=
          Finset.sum_congr rfl fun n _ ↦ by
            rw [show decoupledRobinMode D L kappa (ripeningEigval r s n) .left (-L / 2) = 1 from
              ((isRobinSplitBC_iff ..).mp (hbc n)).1, mul_one]
      _ = _ := hcomp
  · rw [hd .left, ripeningJointSplit_eq_sum_range_three, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hLbc : deriv (decoupledRobinMode D L kappa (ripeningEigval r s n) .left) (L / 2) +
        kappa * decoupledRobinMode D L kappa (ripeningEigval r s n) .left (L / 2) = 0 :=
      ((isRobinSplitBC_iff ..).mp (hbc n)).2.1
    linear_combination (ripeningLeftEig r s n y_exit * ripeningRightEig r s n y) * hLbc
  · rw [ripeningJointSplit_eq_sum_range_three]
    exact Finset.sum_eq_zero fun n _ ↦ by
      rw [show decoupledRobinMode D L kappa (ripeningEigval r s n) .right (-L / 2) = 0 from
        ((isRobinSplitBC_iff ..).mp (hbc n)).2.2.1, mul_zero]
  · rw [hd .right, ripeningJointSplit_eq_sum_range_three, Finset.mul_sum, ← Finset.sum_add_distrib]
    calc _ = ∑ n ∈ Finset.range 3,
          (ripeningLeftEig r s n y_exit * ripeningRightEig r s n y) * kappa :=
        Finset.sum_congr rfl fun n _ ↦ by
          have hRbc : deriv (decoupledRobinMode D L kappa (ripeningEigval r s n) .right) (L / 2) +
              kappa * decoupledRobinMode D L kappa (ripeningEigval r s n) .right (L / 2) = kappa :=
            by simpa only [mul_one] using ((isRobinSplitBC_iff ..).mp (hbc n)).2.2.2
          linear_combination (ripeningLeftEig r s n y_exit * ripeningRightEig r s n y) * hRbc
      _ = _ := by rw [← Finset.sum_mul, hcomp, mul_comm]

/-- **Uniqueness of the ripening--spoiling Robin BVP**: any $C^2$ solution of the coupled backward
Kolmogorov ODE with matching Robin BCs coincides with `ripeningJointSplit` on `[-L / 2, L / 2]`. -/
theorem eq_ripeningJointSplit_of_contDiff {D L kappa r s : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hkappa : 0 ≤ kappa) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r ≠ s)
    (y_exit : RipeningState) {u : SplitSide → ℝ → RipeningState → ℝ}
    (hu_c2 : ∀ side y, ContDiff ℝ 2 (fun x ↦ u side x y))
    (hu_ode : ∀ side, ∀ x ∈ Ioo (-L / 2) (L / 2), ∀ y,
      D * deriv (deriv (fun z ↦ u side z y)) x +
        ∑ y' : RipeningState, ripeningBackwardMatrix r s y y' * u side x y' = 0)
    (hu_bc : ∀ y, IsRobinSplitBC (-L / 2) (L / 2) kappa (if y_exit = y then 1 else 0)
      (fun side x ↦ u side x y)) :
    ∀ side, ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y,
      u side x y = ripeningJointSplit D L kappa r s side y_exit x y := by
  intro side
  let v : ℝ → RipeningState → ℝ := fun x y ↦ ripeningJointSplit D L kappa r s side y_exit x y
  let w : ℝ → RipeningState → ℝ := fun x y ↦ u side x y - v x y
  have hv_c2 : ∀ y, ContDiff ℝ 2 (fun x ↦ v x y) :=
    contDiff_ripeningJointSplit D L kappa r s side y_exit
  have hw_c2 : ∀ y, ContDiff ℝ 2 (fun x ↦ w x y) := fun y ↦ (hu_c2 side y).sub (hv_c2 y)
  have hw_d (y : RipeningState) (x : ℝ) :
      deriv (fun z ↦ w z y) x = deriv (fun z ↦ u side z y) x - deriv (fun z ↦ v z y) x :=
    (((hu_c2 side y).differentiable (by decide) x).hasDerivAt.fun_sub
      ((hv_c2 y).differentiable (by decide) x).hasDerivAt).deriv
  have hw_d2 (y : RipeningState) (x : ℝ) :
      deriv (deriv (fun z ↦ w z y)) x =
        deriv (deriv (fun z ↦ u side z y)) x - deriv (deriv (fun z ↦ v z y)) x := by
    rw [show deriv (fun z ↦ w z y) = fun z ↦
      deriv (fun t ↦ u side t y) z - deriv (fun t ↦ v t y) z from funext (hw_d y)]
    exact (((hu_c2 side y).differentiable_deriv_two x).hasDerivAt.fun_sub
      ((hv_c2 y).differentiable_deriv_two x).hasDerivAt).deriv
  have hQgen := isMarkovGenerator_ripeningBackwardMatrix hr hs
  have hzero := eq_zero_of_cooperative_elliptic_robin (a := -L / 2) (b := L / 2) (D := D)
    (κ := kappa) (u := w) (d_b := fun y ↦ deriv (fun z ↦ w z y) (L / 2))
    (b_drift := fun _ _ ↦ 0) (Q := fun _ ↦ ripeningBackwardMatrix r s)
    (by linarith) hD hkappa
    (fun y ↦ (hw_c2 y).continuous.continuousOn)
    (fun y x _ ↦ (hw_c2 y).differentiable (by decide) x)
    (fun y x _ ↦ (hw_c2 y).differentiable_deriv_two x)
    (fun y ↦ ((hw_c2 y).differentiable (by decide) (L / 2)).hasDerivAt.hasDerivWithinAt)
    (fun _ _ _ _ hyy' ↦ hQgen.offDiag hyy') (fun _ _ y ↦ (hQgen.row_sum y).le)
    ⟨0, fun _ _ _ ↦ by simp⟩
    ⟨max r s, fun _ _ y ↦ by cases y <;> simp [le_max_of_le_left hr]⟩
    (fun x hx y ↦ by
      rw [hw_d2 y x, zero_mul, add_zero]; simp_rw [w, mul_sub, Finset.sum_sub_distrib]
      linarith [hu_ode side x hx y,
        ripeningJointSplit_ode (L := L) (kappa := kappa) hD hr hs hrs side y_exit x y])
    (fun y ↦ by
      have h1 := (isRobinSplitBC_iff ..).mp (hu_bc y)
      have h2 := (isRobinSplitBC_iff ..).mp
        (isRobinSplitBC_ripeningJointSplit hD hL hkappa hr hs hrs y_exit y)
      cases side <;> dsimp [w, v] <;> [linarith [h1.1, h2.1]; linarith [h1.2.2.1, h2.2.2.1]])
    (fun y ↦ by
      have h1 := (isRobinSplitBC_iff ..).mp (hu_bc y)
      have h2 := (isRobinSplitBC_iff ..).mp
        (isRobinSplitBC_ripeningJointSplit hD hL hkappa hr hs hrs y_exit y)
      rw [hw_d y (L / 2)]
      cases side <;> dsimp [w, v] <;> [linarith [h1.2.1, h2.2.1]; linarith [h1.2.2.2, h2.2.2.2]])
  exact fun x hx y ↦ sub_eq_zero.mp (hzero x hx y)

private lemma ripening_sum_y_exit (r s : ℝ) (y : RipeningState) (m : ℝ → ℝ) :
    ∑ y_exit : RipeningState,
      (∑ n ∈ Finset.range 3,
        ripeningLeftEig r s n y_exit * ripeningRightEig r s n y * m (ripeningEigval r s n)) =
      m 0 := by
  rw [Finset.sum_comm]
  have hterm : ∀ n ∈ Finset.range 3,
      ∑ y_exit : RipeningState,
        ripeningLeftEig r s n y_exit * ripeningRightEig r s n y * m (ripeningEigval r s n) =
      if n = 0 then m 0 else 0 := fun n _ ↦ by
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_ripeningLeftEig]
    split_ifs with h0
    · subst h0; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range 3) 0]; simp

/-- Marginalization over `y_exit` (`main.tex:281`) for `ripeningJointSplit`. -/
theorem marginalSplit_ripeningJointSplit (D L kappa r s : ℝ) (side : SplitSide) (x : ℝ)
    (y : RipeningState) :
    marginalSplit Measure.count (ripeningJointSplit D L kappa r s) side x y =
      decoupledRobinMode D L kappa 0 side x := by
  rw [marginalSplit_apply, integral_fintype Integrable.of_finite]
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
    ripeningJointSplit_eq_sum_range_three]
  exact ripening_sum_y_exit r s y (fun lam ↦ decoupledRobinMode D L kappa lam side x)

/-- Full exit normalization: summing `ripeningJointSplit` over both boundaries and all three
exit states equals `1` whenever `0 < L` and `0 ≤ κ`. -/
theorem sum_ripeningJointSplit_eq_one {D L kappa r s : ℝ} (hL : 0 < L) (hkappa : 0 ≤ kappa)
    (x : ℝ) (y : RipeningState) :
    ∑ side : SplitSide, ∑ y_exit : RipeningState,
      ripeningJointSplit D L kappa r s side y_exit x y = 1 := by
  have hinner (side : SplitSide) :
      ∑ y_exit : RipeningState, ripeningJointSplit D L kappa r s side y_exit x y =
        decoupledRobinMode D L kappa 0 side x := by
    simp_rw [ripeningJointSplit_eq_sum_range_three]
    exact ripening_sum_y_exit r s y (fun lam ↦ decoupledRobinMode D L kappa lam side x)
  simp_rw [hinner, sum_splitSide, decoupledRobinMode_zero]
  have hden : 1 + kappa * L ≠ 0 := by positivity
  field_simp [hden]; ring

/-- At a perfectly reflecting right boundary (`κ = 0`), the conditional left-exit splitting
probability coincides identically with the joint splitting probability (Fig. 1a vs. Fig. 1b). -/
theorem condSplitPointwise_ripeningJointSplit_zero_kappa (D L r s : ℝ)
    (y_exit : RipeningState) (x : ℝ) (y : RipeningState) :
    condSplitPointwise Measure.count (ripeningJointSplit D L 0 r s) .left y_exit x y =
      ripeningJointSplit D L 0 r s .left y_exit x y := by
  rw [condSplitPointwise_apply, marginalSplit_ripeningJointSplit, decoupledRobinMode_zero]; simp

/-- Normalization of the pointwise conditional left-exit splitting probability over `y_exit`. -/
theorem sum_condSplitPointwise_ripeningJointSplit_left_eq_one {D L kappa r s : ℝ}
    (hL : 0 < L) (hkappa : 0 ≤ kappa) {x : ℝ} (hx : x ∈ Icc (-L / 2) (L / 2))
    (y : RipeningState) :
    ∑ y_exit : RipeningState,
      condSplitPointwise Measure.count (ripeningJointSplit D L kappa r s) .left y_exit x y = 1 := by
  have hmarg : marginalSplit Measure.count (ripeningJointSplit D L kappa r s) .left x y ≠ 0 := by
    rw [marginalSplit_ripeningJointSplit, decoupledRobinMode_zero]
    exact (div_pos (by nlinarith [hx.2]) (by positivity)).ne'
  have hint := integral_condSplitPointwise_eq_one hmarg
  rw [integral_fintype Integrable.of_finite] at hint
  simpa only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul] using hint


end Papers.arxiv_2508_07386

end
