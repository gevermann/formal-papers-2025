module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Daras, "Conformal
   dimensionality reduction / increase", arXiv:2512.11916 (v1),
   https://arxiv.org/abs/2512.11916. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2512_11916.Conformality

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Conformal

/-!
# Conformal Dimensionality Increase

This module formalizes the iterated inverse-stereographic dimensionality increase construction from
Section 3 of Nicholas J. Daras, *Conformal dimensionality reduction / increase*
(`arXiv:2512.11916v1`), along with exact arithmetic operation counts, global injectivity,
real-analytic smoothness, global conformality, infinitesimal angle preservation, and Möbius
cross-ratio invariance. Finite-dataset counterexamples refuting Theorem 5 and sharp repaired
dimensionality increase theorems are formalized in
`Papers.arxiv_2512_11916.IncreaseObstructions`.

## Main declarations

* `Papers.arxiv_2512_11916.stereoIncreaseStep_mem_sphere`,
  `Papers.arxiv_2512_11916.stereoIncrease_mem_sphere`,
  `Papers.arxiv_2512_11916.stereoIncrease_ne_northPole`: spherical range and recurrence
  properties of `stereoIncreaseStep` and `stereoIncrease`.
* `Papers.arxiv_2512_11916.increaseOpsCount_eq`,
  `Papers.arxiv_2512_11916.increaseOpsCount_Icc_eq`,
  `Papers.arxiv_2512_11916.increaseOpsCount_paper_display_eq`,
  `Papers.arxiv_2512_11916.increaseOpsCount_paper_display_sub`,
  `Papers.arxiv_2512_11916.increaseOpsCount_le`,
  `Papers.arxiv_2512_11916.increaseOpsCount_le_paper_bound`: arithmetic operation counts,
  paper display identities, and polynomial complexity bounds.
* `Papers.arxiv_2512_11916.injective_stereoIncrease`,
  `Papers.arxiv_2512_11916.contDiff_stereoIncrease`,
  `Papers.arxiv_2512_11916.isEmbedding_stereoIncrease`,
  `Papers.arxiv_2512_11916.conformal_stereoIncrease`,
  `Papers.arxiv_2512_11916.preserves_fderiv_angle_stereoIncrease`,
  `Papers.arxiv_2512_11916.angle_deriv_comp_stereoIncrease`,
  `Papers.arxiv_2512_11916.dist_stereoIncreaseStep`,
  `Papers.arxiv_2512_11916.crossRatio_stereoIncrease`: global injectivity, real-analytic
  smoothness, topological embedding, conformality, infinitesimal angle preservation, and Möbius
  cross-ratio invariance.

## Source correspondence

* Section 3 of Nicholas J. Daras, *Conformal dimensionality reduction / increase*
  (`arXiv:2512.11916v1`): iterated inverse-stereographic lifting, operation count, conformality,
  and cross-ratio invariance.

## Formalization notes

* Step 1 indexing convention: lifting $\mathbb{R}^{D+1} \to \mathbb{R}^{D'+1}$ performs
  $D' - D$ single-step inverse-stereographic lifts $\mathcal{P}_m^{-1} : \mathbb{R}^m \to
  \mathcal{S}^m \setminus \{\mathsf{N}\} \subset \mathbb{R}^{m+1}$ indexed by target sphere
  dimension $m = D + 1, \dots, D'$ (equivalently step index $\ell = D, \dots, D' - 1$ in
  `stereoIncreaseStep` and `increaseOpsCount`). In Step 1 and the complexity display of Section 3
  of `arXiv:2512.11916v1`, the loop index is written inclusively as $m = D, \dots, D'$
  ($D' - D + 1$ steps, and $\mathcal{P}_\ell^{-1}$ is written in place of
  $\mathcal{P}_{\ell+1}^{-1}$ on $\mathbb{R}^{\ell+1} \to \mathbb{R}^{\ell+2}$);
  `increaseOpsCount_eq`, `increaseOpsCount_paper_display_eq`, `increaseOpsCount_paper_display_sub`,
  and `increaseOpsCount_Icc_sub` record both the $D' - D$-step count and the exact difference from
  the inclusive sum.
-/

public section

noncomputable section

open Metric
open scoped ContDiff

namespace Papers.arxiv_2512_11916

/-! ### Iterated Inverse-Stereographic Lifting -/

/-- Every point in the image of `stereoIncreaseStep m` lies on the unit hypersphere
$\mathcal{S}^{m+1}$. -/
theorem stereoIncreaseStep_mem_sphere (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    stereoIncreaseStep m x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 :=
  stereoInvAmbient_mem_sphere (m + 1) x

/-- Every point in the image of `stereoIncreaseStep m` differs from `northPole (m + 1)`. -/
theorem stereoIncreaseStep_ne_northPole (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    stereoIncreaseStep m x ≠ northPole (m + 1) :=
  stereoInvAmbient_ne_northPole (m + 1) x

/-- Iterating `stereoIncrease` for zero steps (`D' = D`) is the identity map. -/
@[simp]
theorem stereoIncrease_self (D : ℕ) (x : EuclideanSpace ℝ (Fin (D + 1))) :
    stereoIncrease D D x = x := by
  cases D with
  | zero => rfl
  | succ m => exact dite_eq_left (rfl : m + 1 = m + 1)

/-- Functional identity `stereoIncrease D D = id`. -/
theorem stereoIncrease_self_eq_id (D : ℕ) :
    stereoIncrease D D = id :=
  funext (stereoIncrease_self D)

/-- Right step recurrence for `stereoIncrease` when `D ≤ D'`. -/
theorem stereoIncrease_step_right (D D' : ℕ) (h : D ≤ D')
    (x : EuclideanSpace ℝ (Fin (D + 1))) :
    stereoIncrease D (D' + 1) x = stereoIncreaseStep D' (stereoIncrease D D' x) := by
  have hne : D ≠ D' + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  exact (dite_eq_right hne).trans (ite_eq_left h)

/-- Functional composition recurrence for `stereoIncrease` when `D ≤ D'`. -/
theorem stereoIncrease_comp_step_right (D D' : ℕ) (h : D ≤ D') :
    stereoIncrease D (D' + 1) = stereoIncreaseStep D' ∘ stereoIncrease D D' :=
  funext (stereoIncrease_step_right D D' h)

/-- Single-step evaluation `stereoIncrease D (D + 1) x = stereoIncreaseStep D x`. -/
@[simp]
theorem stereoIncrease_succ_self (D : ℕ) (x : EuclideanSpace ℝ (Fin (D + 1))) :
    stereoIncrease D (D + 1) x = stereoIncreaseStep D x := by
  rw [stereoIncrease_step_right D D le_rfl, stereoIncrease_self]

/-- Transitivity of `stereoIncrease` across intermediate dimensions `D ≤ D' ≤ D''`. -/
theorem stereoIncrease_trans (D D' D'' : ℕ) (h₁ : D ≤ D') (h₂ : D' ≤ D'')
    (x : EuclideanSpace ℝ (Fin (D + 1))) :
    stereoIncrease D' D'' (stereoIncrease D D' x) = stereoIncrease D D'' x := by
  induction h₂ with
  | refl => rw [stereoIncrease_self]
  | @step k hk ih =>
    rw [stereoIncrease_step_right D' k hk, ih,
      stereoIncrease_step_right D k (le_trans h₁ hk)]

/-- For `D < D'`, every image point `stereoIncrease D D' x` lies on the unit hypersphere
$\mathcal{S}^{D'} \subset \mathbb{R}^{D'+1}$. -/
theorem stereoIncrease_mem_sphere (D D' : ℕ) (h : D < D')
    (x : EuclideanSpace ℝ (Fin (D + 1))) :
    stereoIncrease D D' x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (D' + 1))) 1 := by
  cases D' with
  | zero => omega
  | succ m =>
    rw [stereoIncrease_step_right D m (Nat.lt_succ_iff.mp h)]
    exact stereoIncreaseStep_mem_sphere m (stereoIncrease D m x)

/-- For `D < D'`, every image point `stereoIncrease D D' x` differs from `northPole D'`. -/
theorem stereoIncrease_ne_northPole (D D' : ℕ) (h : D < D')
    (x : EuclideanSpace ℝ (Fin (D + 1))) :
    stereoIncrease D D' x ≠ northPole D' := by
  cases D' with
  | zero => omega
  | succ m =>
    rw [stereoIncrease_step_right D m (Nat.lt_succ_iff.mp h)]
    exact stereoIncreaseStep_ne_northPole m (stereoIncrease D m x)

/-! ### Arithmetic Operation Count and Polynomial Complexity -/

/-- Zero steps require zero arithmetic operations. -/
@[simp]
theorem increaseOpsCount_self (n D : ℕ) :
    increaseOpsCount n D D = 0 := by
  rw [increaseOpsCount_def]
  simp

/-- Recurrence for `increaseOpsCount` upon incrementing the target dimension from `D'` to
`D' + 1`. -/
theorem increaseOpsCount_step_right (n D D' : ℕ) (h : D ≤ D') :
    increaseOpsCount n D (D' + 1) = increaseOpsCount n D D' + n * (4 * D' + 8) := by
  rw [increaseOpsCount_def, increaseOpsCount_def, Finset.sum_Ico_succ_top h, mul_add]

/-- Closed-form polynomial expression for `increaseOpsCount n D D'` when `D ≤ D'`. -/
theorem increaseOpsCount_eq (n D D' : ℕ) (h : D ≤ D') :
    increaseOpsCount n D D' =
      4 * n * (D' - D) * D + 2 * n * (D' - D) * (D' - D - 1) + 8 * n * (D' - D) := by
  induction h with
  | refl => simp
  | @step k hk ih =>
    rw [increaseOpsCount_step_right n D k hk, ih]
    set d := k - D
    have hk_eq : k = D + d := (Nat.add_sub_of_le hk).symm
    have hsucc : k + 1 - D = d + 1 := by omega
    rw [hsucc]
    have hquad : 2 * n * d * (d - 1) + 4 * n * d = 2 * n * (d + 1) * d := by
      cases d with
      | zero => simp
      | succ m =>
        simp only [Nat.add_one_sub_one]
        ring
    calc
      4 * n * d * D + 2 * n * d * (d - 1) + 8 * n * d + n * (4 * k + 8)
          = 4 * n * d * D + 2 * n * d * (d - 1) + 8 * n * d + n * (4 * (D + d) + 8) := by
            rw [hk_eq]
      _ = (4 * n * d * D + 4 * n * D) + (2 * n * d * (d - 1) + 4 * n * d) +
            (8 * n * d + 8 * n) := by ring
      _ = 4 * n * (d + 1) * D + 2 * n * (d + 1) * d + 8 * n * (d + 1) := by
            rw [hquad]
            ring
      _ = 4 * n * (d + 1) * D + 2 * n * (d + 1) * (d + 1 - 1) + 8 * n * (d + 1) := by
            simp

/-- Closed-form polynomial expression for the inclusive index sum over `Finset.Icc D D'` when
`D ≤ D'`. -/
theorem increaseOpsCount_Icc_eq (n D D' : ℕ) (h : D ≤ D') :
    n * ∑ l ∈ Finset.Icc D D', (4 * l + 8) =
      4 * n * (D' - D + 1) * D + 2 * n * (D' - D) * (D' - D + 1) + 8 * n * (D' - D + 1) := by
  rw [← Finset.Ico_succ_right_eq_Icc]
  change n * ∑ l ∈ Finset.Ico D (D' + 1), (4 * l + 8) = _
  have h1 : D ≤ D' + 1 := Nat.le_succ_of_le h
  have h2 := increaseOpsCount_eq n D (D' + 1) h1
  rw [increaseOpsCount_def] at h2
  have hsub : D' + 1 - D = D' - D + 1 := by omega
  rw [hsub, Nat.add_one_sub_one] at h2
  rw [h2]
  ring

/-- Exact algebraic identity for the inclusive operation-count expression
$4n \sum_{\ell=D}^{D'} \ell + 8n(D' - D)$ when $D \le D'$. -/
theorem increaseOpsCount_paper_display_eq (n D D' : ℕ) (h : D ≤ D') :
    4 * n * (∑ l ∈ Finset.Icc D D', l) + 8 * n * (D' - D) =
      4 * n * (D' - D + 1) * D + 2 * n * (D' - D) * (D' - D + 1) + 8 * n * (D' - D) := by
  have hIcc := increaseOpsCount_Icc_eq n D D' h
  have hsum :
      n * ∑ l ∈ Finset.Icc D D', (4 * l + 8) =
        4 * n * (∑ l ∈ Finset.Icc D D', l) + 8 * n * (D' - D + 1) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    have hsub : D' + 1 - D = D' - D + 1 := by omega
    rw [hsub]
    ring
  rw [hsum] at hIcc
  have h8 : 8 * n * (D' - D + 1) = 8 * n * (D' - D) + 8 * n := by ring
  rw [h8] at hIcc
  have hassoc :
      (4 * n * (∑ l ∈ Finset.Icc D D', l) + 8 * n * (D' - D)) + 8 * n =
        (4 * n * (D' - D + 1) * D + 2 * n * (D' - D) * (D' - D + 1) + 8 * n * (D' - D)) +
          8 * n := by
    linarith
  exact Nat.add_right_cancel hassoc

/-- Exact difference between the inclusive operation-count expression
$4n \sum_{\ell=D}^{D'} \ell + 8n(D' - D)$ and `increaseOpsCount n D D'` for $D \le D'$. -/
theorem increaseOpsCount_paper_display_sub (n D D' : ℕ) (h : D ≤ D') :
    (4 * n * (∑ l ∈ Finset.Icc D D', l) + 8 * n * (D' - D)) - increaseOpsCount n D D' =
      4 * n * D' := by
  have h1 :
      4 * n * (∑ l ∈ Finset.Icc D D', l) + 8 * n * (D' - D) =
        increaseOpsCount n D D' + 4 * n * D' := by
    rw [← Finset.Ico_succ_right_eq_Icc]
    change 4 * n * (∑ l ∈ Finset.Ico D (D' + 1), l) + 8 * n * (D' - D) = _
    rw [Finset.sum_Ico_succ_top h, increaseOpsCount_def, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    ring
  rw [h1, Nat.add_sub_cancel_left]

/-- Exact off-by-one step-index difference between the full inclusive sum
$n \sum_{\ell=D}^{D'} (4\ell + 8)$ and `increaseOpsCount n D D'` (which sums over
$\ell \in \{D, \dots, D' - 1\}$) for $D \le D'$. -/
theorem increaseOpsCount_Icc_sub (n D D' : ℕ) (h : D ≤ D') :
    (n * ∑ l ∈ Finset.Icc D D', (4 * l + 8)) - increaseOpsCount n D D' =
      4 * n * D' + 8 * n := by
  rw [← Finset.Ico_succ_right_eq_Icc]
  change (n * ∑ l ∈ Finset.Ico D (D' + 1), (4 * l + 8)) - increaseOpsCount n D D' = _
  rw [Finset.sum_Ico_succ_top h, mul_add, ← increaseOpsCount_def, Nat.add_sub_cancel_left]
  ring

/-- Polynomial upper bound `increaseOpsCount n D D' ≤ 12 * n * (D' - D + 1) * (D' + 1)`. -/
theorem increaseOpsCount_le (n D D' : ℕ) :
    increaseOpsCount n D D' ≤ 12 * n * (D' - D + 1) * (D' + 1) := by
  rw [increaseOpsCount_def]
  have hsum : ∑ l ∈ Finset.Ico D D', (4 * l + 8) ≤ (D' - D) * (12 * (D' + 1)) := by
    calc
      ∑ l ∈ Finset.Ico D D', (4 * l + 8)
          ≤ ∑ _l ∈ Finset.Ico D D', (12 * (D' + 1)) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            rw [Finset.mem_Ico] at hl
            omega
      _ = (D' - D) * (12 * (D' + 1)) := by
            simp [Nat.card_Ico, smul_eq_mul]
  calc
    n * ∑ l ∈ Finset.Ico D D', (4 * l + 8)
        ≤ n * ((D' - D) * (12 * (D' + 1))) := Nat.mul_le_mul_left n hsum
    _ ≤ n * ((D' - D + 1) * (12 * (D' + 1))) := by
        refine Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ (Nat.le_succ _))
    _ = 12 * n * (D' - D + 1) * (D' + 1) := by ring

/-- Paper asymptotic bound `increaseOpsCount n D D' ≤ 36 * n * (D' - D) ^ 2 * D`, establishing
$O(n (D' - D)^2 D)$ polynomial operation complexity whenever `1 ≤ D` and `D < D'`. -/
theorem increaseOpsCount_le_paper_bound (n D D' : ℕ) (hD : 1 ≤ D) (h : D < D') :
    increaseOpsCount n D D' ≤ 36 * n * (D' - D) ^ 2 * D := by
  rw [increaseOpsCount_eq n D D' h.le]
  set d := D' - D
  have hd : 1 ≤ d := Nat.sub_pos_of_lt h
  have hd_sq : d ≤ d ^ 2 := by
    calc
      d = d * 1 := (Nat.mul_one d).symm
      _ ≤ d * d := Nat.mul_le_mul_left d hd
      _ = d ^ 2 := (sq d).symm
  have hdD : d ≤ d ^ 2 * D := le_trans hd_sq (Nat.le_mul_of_pos_right (d ^ 2) hD)
  have hd_sub : d * (d - 1) ≤ d ^ 2 * D := by
    calc
      d * (d - 1) ≤ d * d := Nat.mul_le_mul_left d (Nat.sub_le d 1)
      _ = d ^ 2 := (sq d).symm
      _ ≤ d ^ 2 * D := Nat.le_mul_of_pos_right (d ^ 2) hD
  have h1 : 4 * n * d * D ≤ 4 * n * d ^ 2 * D := by
    calc
      4 * n * d * D = 4 * n * D * d := by ring
      _ ≤ 4 * n * D * d ^ 2 := Nat.mul_le_mul_left _ hd_sq
      _ = 4 * n * d ^ 2 * D := by ring
  have h2 : 2 * n * d * (d - 1) ≤ 2 * n * d ^ 2 * D := by
    calc
      2 * n * d * (d - 1) = 2 * n * (d * (d - 1)) := by ring
      _ ≤ 2 * n * (d ^ 2 * D) := Nat.mul_le_mul_left _ hd_sub
      _ = 2 * n * d ^ 2 * D := by ring
  have h3 : 8 * n * d ≤ 8 * n * d ^ 2 * D := by
    calc
      8 * n * d ≤ 8 * n * (d ^ 2 * D) := Nat.mul_le_mul_left _ hdD
      _ = 8 * n * d ^ 2 * D := by ring
  calc
    4 * n * d * D + 2 * n * d * (d - 1) + 8 * n * d
        ≤ 4 * n * d ^ 2 * D + 2 * n * d ^ 2 * D + 8 * n * d ^ 2 * D :=
          Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = 14 * n * d ^ 2 * D := by ring
    _ ≤ 36 * n * d ^ 2 * D := by gcongr; decide

/-! ### Injectivity, Smoothness, Conformality, and Cross-Ratio Invariance -/

/-- Single-step lifting `stereoIncreaseStep m` is globally injective. -/
theorem injective_stereoIncreaseStep (m : ℕ) :
    Function.Injective (stereoIncreaseStep m) := by
  intro x y h
  have h' := congrArg (stereoProjAmbient (m + 1)) h
  simp only [stereoIncreaseStep_apply, stereoProjAmbient_stereoInvAmbient] at h'
  exact h'

/-- Iterated lifting `stereoIncrease D D'` is globally injective whenever `D ≤ D'`. -/
theorem injective_stereoIncrease (D D' : ℕ) (h : D ≤ D') :
    Function.Injective (stereoIncrease D D') := by
  induction h with
  | refl =>
    rw [stereoIncrease_self_eq_id]
    exact Function.injective_id
  | @step k hk ih =>
    rw [stereoIncrease_comp_step_right D k hk]
    exact (injective_stereoIncreaseStep k).comp ih

/-- Any injective $n$-point dataset in $\mathbb{R}^{D+1}$ maps under `stereoIncrease D D'` to an
injective $n$-point dataset in $\mathbb{R}^{D'+1}$. -/
theorem injective_stereoIncrease_dataset (D D' n : ℕ) (h : D ≤ D')
    {X : Fin n → EuclideanSpace ℝ (Fin (D + 1))} (hX : Function.Injective X) :
    Function.Injective (fun ν ↦ stereoIncrease D D' (X ν)) :=
  (injective_stereoIncrease D D' h).comp hX

/-- Single-step lifting `stereoIncreaseStep m` is real-analytic (`ContDiff ℝ ω`). -/
theorem contDiff_stereoIncreaseStep (m : ℕ) :
    ContDiff ℝ ω (stereoIncreaseStep m) :=
  contDiff_stereoInvAmbient (m + 1)

/-- Iterated lifting `stereoIncrease D D'` is real-analytic (`ContDiff ℝ ω`) for all `D, D'`. -/
theorem contDiff_stereoIncrease (D D' : ℕ) :
    ContDiff ℝ ω (stereoIncrease D D') := by
  by_cases h : D ≤ D'
  · induction h with
    | refl =>
      rw [stereoIncrease_self_eq_id]
      exact contDiff_id
    | @step k hk ih =>
      rw [stereoIncrease_comp_step_right D k hk]
      exact (contDiff_stereoIncreaseStep k).comp ih
  · have hzero : stereoIncrease D D' = fun _ ↦ 0 := by
      ext x i
      cases D' with
      | zero =>
        have hne : D ≠ 0 := fun h0 ↦ h (by omega)
        exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v i) (dite_eq_right hne)
      | succ m =>
        have hne : D ≠ m + 1 := fun h0 ↦ h (by omega)
        have hnotle : ¬ D ≤ m := fun hm ↦ h (Nat.le_succ_of_le hm)
        exact congrArg (fun v : EuclideanSpace ℝ (Fin (m + 2)) ↦ v i)
          ((dite_eq_right hne).trans (ite_eq_right hnotle))
    rw [hzero]
    exact contDiff_const

/-- Single-step lifting `stereoIncreaseStep m` is a topological embedding. -/
theorem isEmbedding_stereoIncreaseStep (m : ℕ) :
    Topology.IsEmbedding (stereoIncreaseStep m) := by
  have hcomp :
      stereoIncreaseStep m =
        (fun χ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦
          (χ : EuclideanSpace ℝ (Fin (m + 2)))) ∘
        (fun χ : PuncturedSphere (m + 1) ↦ χ.1) ∘
        (stereoHomeomorph (m + 1)).symm := by
    ext x
    simp [stereoHomeomorph_symm_apply]
  rw [hcomp]
  exact Topology.IsEmbedding.subtypeVal.comp
    (Topology.IsEmbedding.subtypeVal.comp (stereoHomeomorph (m + 1)).symm.isEmbedding)

/-- Iterated lifting `stereoIncrease D D'` is a topological embedding whenever `D ≤ D'`. -/
theorem isEmbedding_stereoIncrease (D D' : ℕ) (h : D ≤ D') :
    Topology.IsEmbedding (stereoIncrease D D') := by
  induction h with
  | refl =>
    rw [stereoIncrease_self_eq_id]
    exact Topology.IsEmbedding.id
  | @step k hk ih =>
    rw [stereoIncrease_comp_step_right D k hk]
    exact (isEmbedding_stereoIncreaseStep k).comp ih

/-- Single-step lifting `stereoIncreaseStep m` is globally conformal. -/
theorem conformal_stereoIncreaseStep (m : ℕ) :
    Conformal (stereoIncreaseStep m) :=
  conformal_stereoInvAmbient (m + 1)

/-- Iterated lifting `stereoIncrease D D'` is globally conformal whenever `D ≤ D'`. -/
theorem conformal_stereoIncrease (D D' : ℕ) (h : D ≤ D') :
    Conformal (stereoIncrease D D') := by
  induction h with
  | refl =>
    rw [stereoIncrease_self_eq_id]
    exact conformal_id
  | @step k hk ih =>
    rw [stereoIncrease_comp_step_right D k hk]
    exact ih.comp (conformal_stereoIncreaseStep k)

/-- The differential of `stereoIncrease D D'` preserves all Euclidean angles between tangent
vectors at every point $x \in \mathbb{R}^{D+1}$ whenever `D ≤ D'`. -/
theorem preserves_fderiv_angle_stereoIncrease (D D' : ℕ) (h : D ≤ D')
    (x u v : EuclideanSpace ℝ (Fin (D + 1))) :
    InnerProductGeometry.angle
      (fderiv ℝ (stereoIncrease D D') x u)
      (fderiv ℝ (stereoIncrease D D') x v) =
    InnerProductGeometry.angle u v := by
  have hx : ConformalAt (stereoIncrease D D') x := conformal_stereoIncrease D D' h x
  exact InnerProductGeometry.ConformalAt.preserves_angle hx.differentiableAt.hasFDerivAt hx u v

/-- For any two curves $\gamma_1, \gamma_2$ intersecting at $t_0$ and differentiable at $t_0$,
`stereoIncrease D D'` preserves the angle between their velocity vectors at $t_0$. -/
theorem angle_deriv_comp_stereoIncrease (D D' : ℕ) (h : D ≤ D')
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin (D + 1))} {t₀ : ℝ}
    (hint : γ₁ t₀ = γ₂ t₀)
    (hγ₁ : DifferentiableAt ℝ γ₁ t₀) (hγ₂ : DifferentiableAt ℝ γ₂ t₀) :
    InnerProductGeometry.angle
      (deriv (stereoIncrease D D' ∘ γ₁) t₀)
      (deriv (stereoIncrease D D' ∘ γ₂) t₀) =
    InnerProductGeometry.angle (deriv γ₁ t₀) (deriv γ₂ t₀) := by
  have hdiff : Differentiable ℝ (stereoIncrease D D') :=
    (conformal_stereoIncrease D D' h).differentiable
  have hd₁ : HasDerivAt (stereoIncrease D D' ∘ γ₁)
      (fderiv ℝ (stereoIncrease D D') (γ₁ t₀) (deriv γ₁ t₀)) t₀ :=
    (hdiff (γ₁ t₀)).hasFDerivAt.comp_hasDerivAt t₀ hγ₁.hasDerivAt
  have hd₂ : HasDerivAt (stereoIncrease D D' ∘ γ₂)
      (fderiv ℝ (stereoIncrease D D') (γ₂ t₀) (deriv γ₂ t₀)) t₀ :=
    (hdiff (γ₂ t₀)).hasFDerivAt.comp_hasDerivAt t₀ hγ₂.hasDerivAt
  rw [hd₁.deriv, hd₂.deriv, ← hint]
  exact preserves_fderiv_angle_stereoIncrease D D' h (γ₁ t₀) (deriv γ₁ t₀) (deriv γ₂ t₀)

/-- Distance distortion formula under `stereoIncreaseStep m` via spherical inversion. -/
theorem dist_stereoIncreaseStep (m : ℕ) (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    dist (stereoIncreaseStep m x) (stereoIncreaseStep m y) =
      (2 / (dist (equatorialEmbed (m + 1) x) (northPole (m + 1)) *
        dist (equatorialEmbed (m + 1) y) (northPole (m + 1)))) * dist x y := by
  simp_rw [stereoIncreaseStep_apply, stereoInvAmbient_eq_inversion]
  have hx : equatorialEmbed (m + 1) x ≠ northPole (m + 1) := by
    intro h
    have hlast := congrArg (fun v ↦ v (Fin.last (m + 1))) h
    rw [equatorialEmbed_apply_last, northPole_apply_last] at hlast
    exact zero_ne_one hlast
  have hy : equatorialEmbed (m + 1) y ≠ northPole (m + 1) := by
    intro h
    have hlast := congrArg (fun v ↦ v (Fin.last (m + 1))) h
    rw [equatorialEmbed_apply_last, northPole_apply_last] at hlast
    exact zero_ne_one hlast
  rw [EuclideanGeometry.dist_inversion_inversion hx hy (Real.sqrt 2),
    Real.sq_sqrt zero_le_two, (equatorialEmbed (m + 1)).dist_map]

/-- Single-step Möbius cross-ratio invariance for `stereoIncreaseStep m` on points with
`a ≠ d` and `b ≠ c`. -/
theorem crossRatio_stereoIncreaseStep (m : ℕ)
    (a b c d : EuclideanSpace ℝ (Fin (m + 1))) (had : a ≠ d) (hbc : b ≠ c) :
    dist (stereoIncreaseStep m a) (stereoIncreaseStep m c) *
        dist (stereoIncreaseStep m b) (stereoIncreaseStep m d) /
      (dist (stereoIncreaseStep m a) (stereoIncreaseStep m d) *
        dist (stereoIncreaseStep m b) (stereoIncreaseStep m c)) =
      dist a c * dist b d / (dist a d * dist b c) := by
  set w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun z ↦ Real.sqrt 2 / dist (equatorialEmbed (m + 1) z) (northPole (m + 1))
  have hdist : ∀ x y, dist (stereoIncreaseStep m x) (stereoIncreaseStep m y) =
      (w x * w y) * dist x y := by
    intro x y
    rw [dist_stereoIncreaseStep]
    have hsq : w x * w y =
        2 / (dist (equatorialEmbed (m + 1) x) (northPole (m + 1)) *
          dist (equatorialEmbed (m + 1) y) (northPole (m + 1))) := by
      simp only [w, div_mul_div_comm, ← sq, Real.sq_sqrt zero_le_two]
    rw [hsq]
  have hden_rhs : dist a d * dist b c ≠ 0 :=
    mul_ne_zero (dist_ne_zero.mpr had) (dist_ne_zero.mpr hbc)
  have hden_lhs :
      dist (stereoIncreaseStep m a) (stereoIncreaseStep m d) *
        dist (stereoIncreaseStep m b) (stereoIncreaseStep m c) ≠ 0 :=
    mul_ne_zero
      (dist_ne_zero.mpr ((injective_stereoIncreaseStep m).ne had))
      (dist_ne_zero.mpr ((injective_stereoIncreaseStep m).ne hbc))
  rw [div_eq_div_iff hden_lhs hden_rhs, hdist a c, hdist b d, hdist a d, hdist b c]
  ring

/-- Global Möbius cross-ratio invariance for `stereoIncrease D D'` whenever `D ≤ D'` on points
with `a ≠ d` and `b ≠ c`. -/
theorem crossRatio_stereoIncrease (D D' : ℕ) (h : D ≤ D')
    (a b c d : EuclideanSpace ℝ (Fin (D + 1))) (had : a ≠ d) (hbc : b ≠ c) :
    dist (stereoIncrease D D' a) (stereoIncrease D D' c) *
        dist (stereoIncrease D D' b) (stereoIncrease D D' d) /
      (dist (stereoIncrease D D' a) (stereoIncrease D D' d) *
        dist (stereoIncrease D D' b) (stereoIncrease D D' c)) =
      dist a c * dist b d / (dist a d * dist b c) := by
  induction h with
  | refl => simp
  | @step k hk ih =>
    rw [stereoIncrease_step_right D k hk, stereoIncrease_step_right D k hk,
      stereoIncrease_step_right D k hk, stereoIncrease_step_right D k hk,
      crossRatio_stereoIncreaseStep k _ _ _ _
        ((injective_stereoIncrease D k hk).ne had)
        ((injective_stereoIncrease D k hk).ne hbc),
      ih]

end Papers.arxiv_2512_11916
