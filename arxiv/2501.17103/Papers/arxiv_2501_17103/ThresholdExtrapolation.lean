module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Boundary Extrapolation Technique for Finite Difference Methods on Complex Domains
   with Cartesian Meshes", arXiv:2501.17103, https://arxiv.org/abs/2501.17103v1, DOI:
   https://doi.org/10.1007/s10915-015-0043-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Algebra.Polynomial.DividedDifference
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Papers.arxiv_2501_17103.NormalLineStencils
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stencil Selection by Thresholding, Smoothness Indicators, and Jump Avoidance

Formalization under standard Lean axioms of ENO3 ghost-extrapolation failure on jumps, seven-step
threshold stencil selection and extrapolation, Jiang–Shu smoothness indicators, central substencil
overlap `M ≤ E(R / 2)`, degree-`< M` polynomial exactness, affine equivariance, and the five-point
step example from Antonio Baeza, Pep Mulet, and David Zorío (`arXiv:2501.17103v1`).

## Main declarations

* `Extrapolation.stepHalf`, `Extrapolation.enoMotivationNodes`, `Extrapolation.enoSubstencil`,
  `Extrapolation.dividedDiff_enoFirstDiffPair_stepHalf`,
  `Extrapolation.eno3_motivation_jump_failure`, `Extrapolation.dividedDiff_enoSubstencil_stepHalf`,
  `Extrapolation.eno3_motivation_literal_xstar_one_typo_counterexample`.
* `Extrapolation.IsClosestNode`, `Extrapolation.closestNodeIdx`, `Extrapolation.substencilPoly`,
  `Extrapolation.polySmoothnessIndicator`, `Extrapolation.polySmoothnessIndicator_eq_zero_iff`,
  `Extrapolation.smoothestSubstencilIdx`,
  `Extrapolation.substencil_jump_avoidance_iff_le_outwardRound`.
* `Extrapolation.candidateVal`, `Extrapolation.derivCorrection`, `Extrapolation.thresholdIndexSet`,
  `Extrapolation.contiguousThresholdStencil`, `Extrapolation.thresholdExtrapolate`,
  `Extrapolation.thresholdExtrapolate_eval_poly_of_natDegree_lt`,
  `Extrapolation.thresholdExtrapolate_affine_equivariant`,
  `Extrapolation.thresholdExtrapolate_stepHalf_worked_example`.

## Source correspondence

`BMZ16a.tex` (`arXiv:2501.17103v1`):
* `\label{sep}`, `\label{sec:motivation}` (lines 569–605): `stepHalf`, `enoMotivationNodes`,
  `enoSubstencil`, `dividedDiff_enoFirstDiffPair_stepHalf`, `dividedDiff_enoSubstencil_stepHalf`,
  `interpolate_enoSubstencil_stepHalf`, `eno3_motivation_jump_failure`.
* Section 4.2, `\label{eq:udef}`
  (lines 607–769, 1518–1523): `IsClosestNode` to `thresholdExtrapolate_stepHalf_worked_example`.

## Formalization Notes

* Line 599: prints $x^* = 1$ ("extrapolation at $x^* = 1$ is $1$,
  which corresponds to the other state of the discontinuity from where $x^*$ is located") instead
  of $x^* = -1$ (line 591); $\chi_{[1/2,+\infty)}(1) = 1$
  (`eno3_motivation_literal_xstar_one_typo_counterexample`).
-/
public section
open Filter Set
open scoped Polynomial
namespace Papers.arxiv_2501_17103.Extrapolation

/-! ### 1. Motivation: ENO3 Failure on Jump Discontinuity -/
section Motivation
/-- Heaviside step function `χ_{[1/2, +∞)}` jumping from `0` to `1` at `x = 1 / 2`. -/
noncomputable def stepHalf : ℝ → ℝ := indicator (Ici (1 / 2 : ℝ)) 1
lemma stepHalf_def : stepHalf = indicator (Ici (1 / 2 : ℝ)) 1 := by rfl
@[simp, grind =] lemma stepHalf_apply (x : ℝ) :
    stepHalf x = indicator (Ici (1 / 2 : ℝ)) 1 x := by rfl
theorem stepHalf_of_lt {x : ℝ} (hx : x < 1 / 2) : stepHalf x = 0 := by
  rw [stepHalf_apply]; exact indicator_of_notMem (fun h ↦ hx.not_ge (mem_Ici.mp h)) 1
theorem stepHalf_of_ge {x : ℝ} (hx : 1 / 2 ≤ x) : stepHalf x = 1 := by
  rw [stepHalf_apply]; exact indicator_of_mem (mem_Ici.mpr hx) 1
/-- Five-point equispaced motivation stencil `x_i = i` (`i : Fin 5`, giving `0, 1, 2, 3, 4`). -/
def enoMotivationNodes (i : Fin 5) : ℝ := (i.val : ℝ)
lemma enoMotivationNodes_def : enoMotivationNodes = fun i : Fin 5 ↦ (i.val : ℝ) := by rfl
@[simp, grind =] lemma enoMotivationNodes_apply (i : Fin 5) : enoMotivationNodes i = i.val := by rfl
theorem strictMono_enoMotivationNodes : StrictMono enoMotivationNodes := fun _ _ hij ↦ by
  rw [enoMotivationNodes_apply, enoMotivationNodes_apply]; exact Nat.cast_lt.mpr hij
/-- Three-node ENO3 substencil `S_r = {x_r, x_{r+1}, x_{r+2}}` (`r : Fin 3`). -/
def enoSubstencil (r j : Fin 3) : ℝ := enoMotivationNodes ⟨r.val + j.val, by omega⟩
lemma enoSubstencil_def (r : Fin 3) :
    enoSubstencil r = fun j : Fin 3 ↦ enoMotivationNodes ⟨r.val + j.val, by omega⟩ := by rfl
@[simp, grind =] lemma enoSubstencil_apply (r j : Fin 3) :
    enoSubstencil r j = ((r.val + j.val : ℕ) : ℝ) := by simp [enoSubstencil]
/-- Adjacent two-node pair inside `enoSubstencil r` used for first-order divided differences. -/
def enoFirstDiffPair (r : Fin 3) (k j : Fin 2) : ℝ := enoSubstencil r ⟨k.val + j.val, by omega⟩
lemma enoFirstDiffPair_def (r : Fin 3) (k : Fin 2) :
    enoFirstDiffPair r k = fun j : Fin 2 ↦ enoSubstencil r ⟨k.val + j.val, by omega⟩ := by rfl
@[simp, grind =] lemma enoFirstDiffPair_apply (r : Fin 3) (k j : Fin 2) :
    enoFirstDiffPair r k j = ((r.val + (k.val + j.val) : ℕ) : ℝ) := by simp [enoFirstDiffPair]
private lemma dividedDiff_fin2 (v : Fin 2 → ℝ) (f : ℝ → ℝ) :
    Lagrange.dividedDiff v f = f (v 0) * (v 0 - v 1)⁻¹ + f (v 1) * (v 1 - v 0)⁻¹ := by
  rw [Lagrange.dividedDiff_apply, Fin.sum_univ_two, show (Finset.univ : Finset (Fin 2)).erase 0 =
    {1} by decide, show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide]; simp
private lemma dividedDiff_fin3 (v : Fin 3 → ℝ) (f : ℝ → ℝ) : Lagrange.dividedDiff v f =
    f (v 0) * ((v 0 - v 1)⁻¹ * (v 0 - v 2)⁻¹) + f (v 1) * ((v 1 - v 0)⁻¹ * (v 1 - v 2)⁻¹) +
      f (v 2) * ((v 2 - v 0)⁻¹ * (v 2 - v 1)⁻¹) := by
  rw [Lagrange.dividedDiff_apply, Fin.sum_univ_three,
    show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide,
    Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
private lemma stepHalf_natVals : stepHalf 0 = 0 ∧ stepHalf 1 = 1 ∧ stepHalf 2 = 1 ∧
    stepHalf 3 = 1 ∧ stepHalf 4 = 1 := ⟨stepHalf_of_lt (by norm_num), stepHalf_of_ge (by norm_num),
  stepHalf_of_ge (by norm_num), stepHalf_of_ge (by norm_num), stepHalf_of_ge (by norm_num)⟩
/-- First-order divided differences of `stepHalf` across `S_0`, `S_1`, and `S_2`. -/
theorem dividedDiff_enoFirstDiffPair_stepHalf :
    Lagrange.dividedDiff (enoFirstDiffPair 0 0) stepHalf = 1 ∧
      Lagrange.dividedDiff (enoFirstDiffPair 0 1) stepHalf = 0 ∧
      (∀ k : Fin 2, Lagrange.dividedDiff (enoFirstDiffPair 1 k) stepHalf = 0) ∧
      (∀ k : Fin 2, Lagrange.dividedDiff (enoFirstDiffPair 2 k) stepHalf = 0) := by
  rcases stepHalf_natVals with ⟨h0, h1, h2, h3, h4⟩; refine ⟨?_, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [dividedDiff_fin2]; simp only [enoFirstDiffPair_apply, Fin.isValue]; norm_num [h0, h1]
  · rw [dividedDiff_fin2]; simp only [enoFirstDiffPair_apply, Fin.isValue]; norm_num [h1, h2]
  · fin_cases k <;>
    · rw [dividedDiff_fin2]; simp only [enoFirstDiffPair_apply, Fin.isValue]; norm_num [h1, h2, h3]
  · fin_cases k <;>
    · rw [dividedDiff_fin2]; simp only [enoFirstDiffPair_apply, Fin.isValue]; norm_num [h2, h3, h4]
/-- Second-order divided differences of `stepHalf` on `S_0` (`|·| = 1 / 2 > 0`) vs `S_1, S_2`. -/
theorem dividedDiff_enoSubstencil_stepHalf :
    Lagrange.dividedDiff (enoSubstencil 0) stepHalf = -(1 / 2 : ℝ) ∧
      |Lagrange.dividedDiff (enoSubstencil 0) stepHalf| = 1 / 2 ∧
      Lagrange.dividedDiff (enoSubstencil 1) stepHalf = 0 ∧
      Lagrange.dividedDiff (enoSubstencil 2) stepHalf = 0 := by
  rcases stepHalf_natVals with ⟨h0, h1, h2, h3, h4⟩
  have hd0 : Lagrange.dividedDiff (enoSubstencil 0) stepHalf = -(1 / 2 : ℝ) := by
    rw [dividedDiff_fin3]; simp only [enoSubstencil_apply, Fin.isValue]; norm_num [h0, h1, h2]
  refine ⟨hd0, by rw [hd0]; norm_num, ?_, ?_⟩
  · rw [dividedDiff_fin3]; simp only [enoSubstencil_apply, Fin.isValue]; norm_num [h1, h2, h3]
  · rw [dividedDiff_fin3]; simp only [enoSubstencil_apply, Fin.isValue]; norm_num [h2, h3, h4]
/-- On both smooth substencils `S_1` and `S_2`, the Lagrange interpolant of `stepHalf` is `1`. -/
theorem interpolate_enoSubstencil_stepHalf :
    Lagrange.interpolate Finset.univ (enoSubstencil 1) (stepHalf ∘ enoSubstencil 1) = 1 ∧
      Lagrange.interpolate Finset.univ (enoSubstencil 2) (stepHalf ∘ enoSubstencil 2) = 1 := by
  have hinj : ∀ r : Fin 3, Set.InjOn (enoSubstencil r) ↑(Finset.univ : Finset (Fin 3)) :=
    fun r _ _ _ _ h ↦ by
      simp only [enoSubstencil_apply, Nat.cast_inj] at h; exact Fin.ext (by omega)
  have h1 : stepHalf ∘ enoSubstencil 1 = 1 := by
    ext j; fin_cases j <;> exact stepHalf_of_ge (by simp only [enoSubstencil_apply]; norm_num)
  have h2 : stepHalf ∘ enoSubstencil 2 = 1 := by
    ext j; fin_cases j <;> exact stepHalf_of_ge (by simp only [enoSubstencil_apply]; norm_num)
  exact ⟨h1 ▸ Lagrange.interpolate_one (hinj 1) Finset.univ_nonempty,
    h2 ▸ Lagrange.interpolate_one (hinj 2) Finset.univ_nonempty⟩
/-- ENO3 and WENO failure at `xStar = -1`: smooth substencils `S_1, S_2` extrapolate `1 ≠ 0`. -/
theorem eno3_motivation_jump_failure {ω₁ ω₂ : ℝ} (hω : ω₁ + ω₂ = 1) :
    let p₁ := Lagrange.interpolate Finset.univ (enoSubstencil 1) (stepHalf ∘ enoSubstencil 1)
    let p₂ := Lagrange.interpolate Finset.univ (enoSubstencil 2) (stepHalf ∘ enoSubstencil 2)
    p₁.eval (-1) = 1 ∧ p₂.eval (-1) = 1 ∧ ω₁ * p₁.eval (-1) + ω₂ * p₂.eval (-1) = 1 ∧
      stepHalf (-1) = 0 ∧ p₁.eval (-1) ≠ stepHalf (-1) := by
  dsimp only; rcases interpolate_enoSubstencil_stepHalf with ⟨hp1, hp2⟩
  rw [hp1, hp2, Polynomial.eval_one, stepHalf_of_lt (by norm_num : (-1 : ℝ) < 1 / 2)]
  exact ⟨rfl, rfl, by linarith, rfl, one_ne_zero⟩
/-- Counterexample to the literal print `x^* = 1`: `stepHalf 1 = 1` vs `stepHalf (-1) = 0 ≠ 1`. -/
theorem eno3_motivation_literal_xstar_one_typo_counterexample :
    let p₁ := Lagrange.interpolate Finset.univ (enoSubstencil 1) (stepHalf ∘ enoSubstencil 1)
    p₁.eval 1 = stepHalf 1 ∧ stepHalf 1 = 1 ∧ p₁.eval (-1) = 1 ∧ stepHalf (-1) = 0 ∧
      p₁.eval (-1) ≠ stepHalf (-1) := by
  dsimp only; rcases interpolate_enoSubstencil_stepHalf with ⟨hp1, _⟩
  rw [hp1, Polynomial.eval_one, Polynomial.eval_one, stepHalf_of_ge (by norm_num : (1 : ℝ) / 2 ≤ 1),
    stepHalf_of_lt (by norm_num : (-1 : ℝ) < 1 / 2)]; exact ⟨rfl, rfl, rfl, rfl, one_ne_zero⟩
end Motivation

/-! ### 2. Closest Node, Substencils, and Jiang–Shu Smoothness Indicator -/
section ClosestNodeAndSubstencils
variable {R M : ℕ}
/-- Predicate stating that `i₀ : Fin R` minimizes `|x i - xStar|` across the stencil. -/
def IsClosestNode (x : Fin R → ℝ) (xStar : ℝ) (i₀ : Fin R) : Prop :=
  ∀ i : Fin R, |x i₀ - xStar| ≤ |x i - xStar|
lemma isClosestNode_def : @IsClosestNode R = fun x xStar i₀ ↦ ∀ i, |x i₀ - xStar| ≤ |x i - xStar| :=
  by rfl
@[simp, grind =] lemma isClosestNode_iff {x : Fin R → ℝ} {xStar : ℝ} {i₀ : Fin R} :
    IsClosestNode x xStar i₀ ↔ ∀ i : Fin R, |x i₀ - xStar| ≤ |x i - xStar| := by rfl
theorem exists_isClosestNode (hR : 1 ≤ R) (x : Fin R → ℝ) (xStar : ℝ) :
    ∃ i₀ : Fin R, IsClosestNode x xStar i₀ := by
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i : Fin R ↦ |x i - xStar|)
    ⟨⟨0, hR⟩, Finset.mem_univ _⟩
  exact ⟨i₀, isClosestNode_iff.mpr fun i ↦ hmin i (Finset.mem_univ i)⟩
/-- Deterministic closest node index: the smallest index `i₀ : Fin R` minimizing `|x i - xStar|`. -/
noncomputable def closestNodeIdx (hR : 1 ≤ R) (x : Fin R → ℝ) (xStar : ℝ) : Fin R :=
  (@Finset.filter (Fin R) (IsClosestNode x xStar) (Classical.decPred _) Finset.univ).min'
    ((@Finset.filter_nonempty_iff _ _ (Classical.decPred _) Finset.univ).mpr
      (Exists.elim (exists_isClosestNode hR x xStar) fun i hi ↦ ⟨i, Finset.mem_univ i, hi⟩))
lemma closestNodeIdx_def (hR : 1 ≤ R) : closestNodeIdx hR = fun x xStar ↦
    (@Finset.filter (Fin R) (IsClosestNode x xStar) (Classical.decPred _) Finset.univ).min'
      ((@Finset.filter_nonempty_iff _ _ (Classical.decPred _) Finset.univ).mpr
        (Exists.elim (exists_isClosestNode hR x xStar)
          fun i hi ↦ ⟨i, Finset.mem_univ i, hi⟩)) := by rfl
theorem isClosestNode_closestNodeIdx (hR : 1 ≤ R) (x : Fin R → ℝ) (xStar : ℝ) :
    IsClosestNode x xStar (closestNodeIdx hR x xStar) := by
  rw [congrFun₂ (closestNodeIdx_def hR) x xStar]
  exact ((@Finset.mem_filter (Fin R) (IsClosestNode x xStar) (Classical.decPred _) _ _).mp
    (Finset.min'_mem _ _)).2
theorem closestNodeIdx_le_of_isClosestNode (hR : 1 ≤ R) {x : Fin R → ℝ} {xStar : ℝ} {i : Fin R}
    (hi : IsClosestNode x xStar i) : closestNodeIdx hR x xStar ≤ i := by
  rw [congrFun₂ (closestNodeIdx_def hR) x xStar]; exact Finset.min'_le _ i
    ((@Finset.mem_filter (Fin R) (IsClosestNode x xStar) (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ i, hi⟩)
/-- Left-extrapolation uniqueness: when `StrictMono x` and `xStar ≤ x 0`, index `0` is unique. -/
theorem isClosestNode_iff_zero_of_le_first (hR : 1 ≤ R) {x : Fin R → ℝ} (hx : StrictMono x)
    {xStar : ℝ} (hle : xStar ≤ x ⟨0, hR⟩) (i : Fin R) : IsClosestNode x xStar i ↔ i = ⟨0, hR⟩ := by
  rw [isClosestNode_iff]; refine ⟨fun hi ↦ ?_, fun h ↦ h ▸ fun j ↦ ?_⟩
  · by_contra hne
    have hlt : x ⟨0, hR⟩ < x i := hx (Fin.lt_def.mpr
      (Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext (by simpa using h0))))
    have hle0 := hi ⟨0, hR⟩
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hle0; linarith
  · have hmono : x ⟨0, hR⟩ ≤ x j := hx.monotone (Fin.le_def.mpr (Nat.zero_le _))
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
theorem closestNodeIdx_eq_zero_of_le_first (hR : 1 ≤ R) {x : Fin R → ℝ} (hx : StrictMono x)
    {xStar : ℝ} (hle : xStar ≤ x ⟨0, hR⟩) : closestNodeIdx hR x xStar = ⟨0, hR⟩ :=
  (isClosestNode_iff_zero_of_le_first hR hx hle _).mp (isClosestNode_closestNodeIdx hR x xStar)
/-- Right-extrapolation uniqueness: when `StrictMono x` and `x (R - 1) ≤ xStar`, `R - 1` is
unique. -/
theorem isClosestNode_iff_last_of_last_le (hR : 1 ≤ R) {x : Fin R → ℝ} (hx : StrictMono x)
    {xStar : ℝ} (hge : x ⟨R - 1, by omega⟩ ≤ xStar) (i : Fin R) :
    IsClosestNode x xStar i ↔ i = ⟨R - 1, by omega⟩ := by
  rw [isClosestNode_iff]; refine ⟨fun hi ↦ ?_, fun h ↦ h ▸ fun j ↦ ?_⟩
  · by_contra hne
    have hlt : x i < x ⟨R - 1, by omega⟩ :=
      hx (lt_of_le_of_ne (Fin.le_def.mpr (by dsimp; omega)) hne)
    have hle_last := hi ⟨R - 1, by omega⟩
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hle_last; linarith
  · have hmono : x j ≤ x ⟨R - 1, by omega⟩ := hx.monotone (Fin.le_def.mpr (by dsimp; omega))
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
theorem closestNodeIdx_eq_last_of_last_le (hR : 1 ≤ R) {x : Fin R → ℝ} (hx : StrictMono x)
    {xStar : ℝ} (hge : x ⟨R - 1, by omega⟩ ≤ xStar) :
    closestNodeIdx hR x xStar = ⟨R - 1, by omega⟩ :=
  (isClosestNode_iff_last_of_last_le hR hx hge _).mp (isClosestNode_closestNodeIdx hR x xStar)
/-- Nodes `x_{r + j}` (`j : Fin M`) of the `r`-th `M`-point substencil `S_r`. -/
def substencilNodes (hMR : M ≤ R) (x : Fin R → ℝ) (r : Fin (R - M + 1)) (j : Fin M) : ℝ :=
  x ⟨r.val + j.val, by omega⟩
lemma substencilNodes_def (hMR : M ≤ R) :
    substencilNodes hMR = fun x r j ↦ x ⟨r.val + j.val, by omega⟩ := by rfl
@[simp, grind =] lemma substencilNodes_apply (hMR : M ≤ R) (x : Fin R → ℝ) (r : Fin (R - M + 1))
    (j : Fin M) : substencilNodes hMR x r j = x ⟨r.val + j.val, by omega⟩ := by rfl
/-- Nodal values `u_{r + j}` (`j : Fin M`) on the `r`-th `M`-point substencil `S_r`. -/
def substencilValues (hMR : M ≤ R) (u : Fin R → ℝ) (r : Fin (R - M + 1)) (j : Fin M) : ℝ :=
  u ⟨r.val + j.val, by omega⟩
lemma substencilValues_def (hMR : M ≤ R) :
    substencilValues hMR = fun u r j ↦ u ⟨r.val + j.val, by omega⟩ := by rfl
@[simp, grind =] lemma substencilValues_apply (hMR : M ≤ R) (u : Fin R → ℝ) (r : Fin (R - M + 1))
    (j : Fin M) : substencilValues hMR u r j = u ⟨r.val + j.val, by omega⟩ := by rfl
theorem strictMono_substencilNodes (hMR : M ≤ R) {x : Fin R → ℝ} (hx : StrictMono x)
    (r : Fin (R - M + 1)) : StrictMono (substencilNodes hMR x r) := fun _ _ hij ↦ by
  rw [substencilNodes_apply, substencilNodes_apply]
  exact hx (Fin.lt_def.mpr (Nat.add_lt_add_left hij r.val))
/-- Lagrange interpolating polynomial `p_r` associated with the `r`-th `M`-point substencil. -/
noncomputable def substencilPoly (hMR : M ≤ R) (x u : Fin R → ℝ)
    (r : Fin (R - M + 1)) : Polynomial ℝ :=
  Lagrange.interpolate Finset.univ (substencilNodes hMR x r) (substencilValues hMR u r)
lemma substencilPoly_def (hMR : M ≤ R) : substencilPoly hMR = fun x u r ↦
    Lagrange.interpolate Finset.univ (substencilNodes hMR x r) (substencilValues hMR u r) := by rfl
@[simp, grind =] lemma substencilPoly_apply (hMR : M ≤ R) (x u : Fin R → ℝ) (r : Fin (R - M + 1)) :
    substencilPoly hMR x u r =
      Lagrange.interpolate Finset.univ (substencilNodes hMR x r) (substencilValues hMR u r) := by
  rfl
theorem eval_substencilPoly_at_node (hMR : M ≤ R) {x : Fin R → ℝ} (hx : StrictMono x)
    (u : Fin R → ℝ) (r : Fin (R - M + 1)) (j : Fin M) :
    (substencilPoly hMR x u r).eval (x ⟨r.val + j.val, by omega⟩) = u ⟨r.val + j.val, by omega⟩ :=
  by simpa [substencilPoly_apply] using Lagrange.eval_interpolate_at_node (substencilValues hMR u r)
      (strictMono_substencilNodes hMR hx r).injective.injOn (Finset.mem_univ j)
/-- Polynomial reproduction for `substencilPoly` on polynomials of degree `< M`. -/
theorem substencilPoly_eq_of_eval_eq (hMR : M ≤ R) {x : Fin R → ℝ} (hx : StrictMono x)
    {u : Fin R → ℝ} {P : Polynomial ℝ} (hdeg : P.natDegree < M)
    (hu : ∀ i : Fin R, u i = P.eval (x i)) (r : Fin (R - M + 1)) :
    substencilPoly hMR x u r = P := by
  have hPdeg : P.degree < (Finset.univ : Finset (Fin M)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hdeg)
  rw [substencilPoly_apply, show substencilValues hMR u r =
    fun j ↦ P.eval (substencilNodes hMR x r j) by ext j; simp [hu]]
  exact (Lagrange.eq_interpolate (strictMono_substencilNodes hMR hx r).injective.injOn hPdeg).symm
/-- Affine equivariance of `substencilPoly` under `u ↦ α * u + β` (`1 ≤ M`, `StrictMono x`). -/
theorem substencilPoly_affine (hM : 1 ≤ M) (hMR : M ≤ R) {x : Fin R → ℝ} (hx : StrictMono x)
    (u : Fin R → ℝ) (α β : ℝ) (r : Fin (R - M + 1)) :
    substencilPoly hMR x (fun i ↦ α * u i + β) r =
      Polynomial.C α * substencilPoly hMR x u r + Polynomial.C β := by
  rw [substencilPoly_apply, substencilPoly_apply, show substencilValues hMR (fun i ↦ α * u i + β) r
    = α • substencilValues hMR u r + β • (1 : Fin M → ℝ) by ext j; simp [smul_eq_mul], map_add,
    map_smul, map_smul, Lagrange.interpolate_one
      (strictMono_substencilNodes hMR hx r).injective.injOn ⟨⟨0, hM⟩, Finset.mem_univ _⟩,
    Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, mul_one]
/-- Jiang–Shu polynomial smoothness indicator
`∑ k ∈ [1, M), ∫_{a}^{b} (b - a)^{2k - 1} (p^{(k)}(t))^2 dt`. -/
noncomputable def polySmoothnessIndicator (M : ℕ) (a b : ℝ) (p : Polynomial ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 M,
    ∫ t in a..b, (b - a) ^ (2 * k - 1) * ((Polynomial.derivative^[k] p).eval t) ^ 2
lemma polySmoothnessIndicator_def : polySmoothnessIndicator = fun M a b p ↦ ∑ k ∈ Finset.Ico 1 M,
    ∫ t in a..b, (b - a) ^ (2 * k - 1) * ((Polynomial.derivative^[k] p).eval t) ^ 2 := by rfl
@[simp, grind =] lemma polySmoothnessIndicator_apply (M : ℕ) (a b : ℝ) (p : Polynomial ℝ) :
    polySmoothnessIndicator M a b p = ∑ k ∈ Finset.Ico 1 M,
      ∫ t in a..b, (b - a) ^ (2 * k - 1) * ((Polynomial.derivative^[k] p).eval t) ^ 2 := by rfl
theorem polySmoothnessIndicator_nonneg (M : ℕ) {a b : ℝ} (hab : a ≤ b) (p : Polynomial ℝ) :
    0 ≤ polySmoothnessIndicator M a b p := by
  rw [polySmoothnessIndicator_apply]; exact Finset.sum_nonneg fun _ _ ↦
    intervalIntegral.integral_nonneg hab fun _ _ ↦
      mul_nonneg (pow_nonneg (sub_nonneg.mpr hab) _) (sq_nonneg _)
theorem polySmoothnessIndicator_C (M : ℕ) (a b c : ℝ) :
    polySmoothnessIndicator M a b (Polynomial.C c) = 0 := by
  rw [polySmoothnessIndicator_apply]; refine Finset.sum_eq_zero fun k hk ↦ ?_
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp (Finset.mem_Ico.mp hk).1)
    with ⟨m, rfl⟩; simp [Function.iterate_succ_apply]
theorem polySmoothnessIndicator_add_C (M : ℕ) (a b β : ℝ) (p : Polynomial ℝ) :
    polySmoothnessIndicator M a b (p + Polynomial.C β) = polySmoothnessIndicator M a b p := by
  rw [polySmoothnessIndicator_apply, polySmoothnessIndicator_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp (Finset.mem_Ico.mp hk).1)
    with ⟨m, rfl⟩; simp [Function.iterate_succ_apply]
private lemma iterate_derivative_C_mul (k : ℕ) (α : ℝ) (p : Polynomial ℝ) :
    Polynomial.derivative^[k] (Polynomial.C α * p) =
      Polynomial.C α * Polynomial.derivative^[k] p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Polynomial.derivative_C_mul, ih, Function.iterate_succ_apply]
theorem polySmoothnessIndicator_smul (M : ℕ) (a b α : ℝ) (p : Polynomial ℝ) :
    polySmoothnessIndicator M a b (α • p) = α ^ 2 * polySmoothnessIndicator M a b p := by
  rw [Polynomial.smul_eq_C_mul, polySmoothnessIndicator_apply, polySmoothnessIndicator_apply,
    Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iterate_derivative_C_mul, ← intervalIntegral.integral_const_mul]
  congr 1; ext t; simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring
/-- For `2 ≤ M` and `a < b`, `polySmoothnessIndicator M a b p = 0` iff `p.natDegree ≤ 0`. -/
theorem polySmoothnessIndicator_eq_zero_iff (hM : 2 ≤ M) {a b : ℝ} (hab : a < b)
    {p : Polynomial ℝ} : polySmoothnessIndicator M a b p = 0 ↔ p.natDegree ≤ 0 := by
  refine ⟨fun hzero ↦ ?_, fun hdeg ↦ by
    rw [Polynomial.eq_C_of_natDegree_le_zero hdeg, polySmoothnessIndicator_C]⟩
  rw [polySmoothnessIndicator_apply, Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦
      mul_nonneg (pow_nonneg (sub_nonneg.mpr hab.le) _) (sq_nonneg _))] at hzero
  have hk1 := hzero 1 (Finset.mem_Ico.mpr ⟨le_rfl, hM⟩)
  simp only [Nat.mul_one, Nat.add_one_sub_one, pow_one, Function.iterate_one] at hk1
  let g : ℝ → ℝ := fun t ↦ (b - a) * (p.derivative.eval t) ^ 2
  have hg_cont : Continuous g :=
    continuous_const.mul ((Lagrange.contDiff_polynomial_eval p.derivative 0).continuous.pow 2)
  have hg_nn : ∀ t, 0 ≤ g t := fun t ↦ mul_nonneg (sub_nonneg.mpr hab.le) (sq_nonneg _)
  have hF_zero : ∀ x ∈ Set.Icc a b, ∫ t in a..x, g t = 0 := fun x hx ↦ by
    have h1 : 0 ≤ ∫ t in a..x, g t := intervalIntegral.integral_nonneg hx.1 fun t _ ↦ hg_nn t
    have h2 : 0 ≤ ∫ t in x..b, g t := intervalIntegral.integral_nonneg hx.2 fun t _ ↦ hg_nn t
    linarith [hk1, intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) a x)
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) x b)]
  have hroot_Ioo : Set.Ioo a b ⊆ {t | Polynomial.IsRoot p.derivative t} := fun x hx ↦ by
    have hev : (fun u ↦ ∫ t in a..u, g t) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) hF_zero
    have hgx := ((hg_cont.integral_hasStrictDerivAt a x).hasDerivAt.congr_of_eventuallyEq
      hev.symm).unique (hasDerivAt_const x 0)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hgx).resolve_left (sub_ne_zero.mpr hab.ne'))
  exact (Polynomial.derivative_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot p.derivative
    ((Set.Ioo_infinite hab).mono hroot_Ioo))).le
/-- Jiang–Shu smoothness indicator of the `r`-th substencil `S_r` over `[x_r, x_{r + M - 1}]`. -/
noncomputable def substencilIndicator (hM : 1 ≤ M) (hMR : M ≤ R) (x u : Fin R → ℝ)
    (r : Fin (R - M + 1)) : ℝ :=
  polySmoothnessIndicator M (x ⟨r.val, by omega⟩) (x ⟨r.val + M - 1, by omega⟩)
    (substencilPoly hMR x u r)
lemma substencilIndicator_def (hM : 1 ≤ M) (hMR : M ≤ R) : substencilIndicator hM hMR =
    fun x u r ↦ polySmoothnessIndicator M (x ⟨r.val, by omega⟩) (x ⟨r.val + M - 1, by omega⟩)
      (substencilPoly hMR x u r) := by rfl
@[simp, grind =] lemma substencilIndicator_apply (hM : 1 ≤ M) (hMR : M ≤ R) (x u : Fin R → ℝ)
    (r : Fin (R - M + 1)) : substencilIndicator hM hMR x u r =
      polySmoothnessIndicator M (x ⟨r.val, by omega⟩) (x ⟨r.val + M - 1, by omega⟩)
        (substencilPoly hMR x u r) := by rfl
/-- Predicate stating that `r₀` minimizes `substencilIndicator` over all `M`-point substencils. -/
def IsSmoothestSubstencil (hM : 1 ≤ M) (hMR : M ≤ R) (x u : Fin R → ℝ)
    (r₀ : Fin (R - M + 1)) : Prop :=
  ∀ r : Fin (R - M + 1), substencilIndicator hM hMR x u r₀ ≤ substencilIndicator hM hMR x u r
lemma isSmoothestSubstencil_def (hM : 1 ≤ M) (hMR : M ≤ R) : IsSmoothestSubstencil hM hMR =
    fun x u r₀ ↦ ∀ r, substencilIndicator hM hMR x u r₀ ≤ substencilIndicator hM hMR x u r := by rfl
@[simp, grind =] lemma isSmoothestSubstencil_iff {hM : 1 ≤ M} {hMR : M ≤ R} {x u : Fin R → ℝ}
    {r₀ : Fin (R - M + 1)} : IsSmoothestSubstencil hM hMR x u r₀ ↔ ∀ r : Fin (R - M + 1),
      substencilIndicator hM hMR x u r₀ ≤ substencilIndicator hM hMR x u r := by rfl
theorem exists_isSmoothestSubstencil (hM : 1 ≤ M) (hMR : M ≤ R) (x u : Fin R → ℝ) :
    ∃ r₀ : Fin (R - M + 1), IsSmoothestSubstencil hM hMR x u r₀ := by
  obtain ⟨r₀, -, hmin⟩ := Finset.exists_min_image Finset.univ (substencilIndicator hM hMR x u)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact ⟨r₀, isSmoothestSubstencil_iff.mpr fun r ↦ hmin r (Finset.mem_univ r)⟩
/-- Deterministic smoothest substencil index: least `r₀` minimizing `substencilIndicator`. -/
noncomputable def smoothestSubstencilIdx (hM : 1 ≤ M) (hMR : M ≤ R) (x u : Fin R → ℝ) :
    Fin (R - M + 1) :=
  (@Finset.filter _ (IsSmoothestSubstencil hM hMR x u) (Classical.decPred _) Finset.univ).min'
    ((@Finset.filter_nonempty_iff _ _ (Classical.decPred _) Finset.univ).mpr
      (Exists.elim (exists_isSmoothestSubstencil hM hMR x u)
        fun r hr ↦ ⟨r, Finset.mem_univ r, hr⟩))
lemma smoothestSubstencilIdx_def (hM : 1 ≤ M) (hMR : M ≤ R) : smoothestSubstencilIdx hM hMR =
    fun x u ↦ (@Finset.filter _ (IsSmoothestSubstencil hM hMR x u)
      (Classical.decPred _) Finset.univ).min'
      ((@Finset.filter_nonempty_iff _ _ (Classical.decPred _) Finset.univ).mpr
        (Exists.elim (exists_isSmoothestSubstencil hM hMR x u)
          fun r hr ↦ ⟨r, Finset.mem_univ r, hr⟩)) := by rfl
theorem isSmoothestSubstencil_smoothestSubstencilIdx (hM : 1 ≤ M) (hMR : M ≤ R) (x u : Fin R → ℝ) :
    IsSmoothestSubstencil hM hMR x u (smoothestSubstencilIdx hM hMR x u) := by
  rw [congrFun₂ (smoothestSubstencilIdx_def hM hMR) x u]
  exact ((@Finset.mem_filter _ (IsSmoothestSubstencil hM hMR x u) (Classical.decPred _) _ _).mp
    (Finset.min'_mem _ _)).2
theorem smoothestSubstencilIdx_le_of_isSmoothest (hM : 1 ≤ M) (hMR : M ≤ R) {x u : Fin R → ℝ}
    {r : Fin (R - M + 1)} (hr : IsSmoothestSubstencil hM hMR x u r) :
    smoothestSubstencilIdx hM hMR x u ≤ r := by
  rw [congrFun₂ (smoothestSubstencilIdx_def hM hMR) x u]; exact Finset.min'_le _ r
    ((@Finset.mem_filter _ (IsSmoothestSubstencil hM hMR x u) (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ r, hr⟩)
end ClosestNodeAndSubstencils

/-! ### 3. Central Overlap and `M ≤ E(R / 2)` Jump-Avoidance Criterion -/
section CentralOverlap
/-- Discrete index set `{idx < R | r ≤ idx ∧ idx < r + M}` of the `r`-th `M`-point substencil. -/
def substencilIdxSet (R M r : ℕ) : Finset ℕ :=
  (Finset.range R).filter fun idx ↦ r ≤ idx ∧ idx < r + M
lemma substencilIdxSet_def : substencilIdxSet =
    fun R M r ↦ (Finset.range R).filter fun idx ↦ r ≤ idx ∧ idx < r + M := by rfl
@[simp, grind =] lemma mem_substencilIdxSet_iff {R M r idx : ℕ} :
    idx ∈ substencilIdxSet R M r ↔ idx < R ∧ r ≤ idx ∧ idx < r + M := by simp [substencilIdxSet]
theorem substencilIdxSet_eq_Ico {R M r : ℕ} (hr : r + M ≤ R) :
    substencilIdxSet R M r = Finset.Ico r (r + M) := by
  ext idx; simp only [mem_substencilIdxSet_iff, Finset.mem_Ico]; omega
/-- Single-node overlap: for `idx < R`, `idx` belongs to every `S_r` iff `R - M ≤ idx < M`. -/
theorem mem_all_substencilIdxSet_iff {R M idx : ℕ} (hidx : idx < R) :
    (∀ r ≤ R - M, idx ∈ substencilIdxSet R M r) ↔ R - M ≤ idx ∧ idx < M :=
  ⟨fun hall ↦ ⟨(mem_substencilIdxSet_iff.mp (hall (R - M) le_rfl)).2.1,
    by simpa using (mem_substencilIdxSet_iff.mp (hall 0 (Nat.zero_le _))).2.2⟩,
    fun ⟨_, _⟩ _ _ ↦ mem_substencilIdxSet_iff.mpr ⟨hidx, by omega, by omega⟩⟩
/-- Adjacent-pair overlap: `{idx, idx + 1}` belongs to all `S_r` iff `E(R / 2) < M`. -/
theorem exists_adjacent_pair_mem_all_substencilIdxSet_iff {R M : ℕ} (hMR : M ≤ R) :
    (∃ idx : ℕ, idx + 1 < R ∧
        ∀ r ≤ R - M, idx ∈ substencilIdxSet R M r ∧ idx + 1 ∈ substencilIdxSet R M r) ↔
      CartesianMesh.outwardRound ((R : ℝ) / 2) < (M : ℤ) := by
  rw [CartesianMesh.outwardRound_half_natCast]; refine ⟨fun ⟨idx, hidx1, hall⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · have h0 := (mem_all_substencilIdxSet_iff (by omega : idx < R)).mp fun r hr ↦ (hall r hr).1
    have h1 := (mem_all_substencilIdxSet_iff hidx1).mp fun r hr ↦ (hall r hr).2
    exact_mod_cast (show (R + 1) / 2 < M by omega)
  · have hnat : (R + 1) / 2 < M := by exact_mod_cast hlt
    exact ⟨R - M, by omega, fun r hr ↦
      ⟨mem_substencilIdxSet_iff.mpr ⟨by omega, by omega, by omega⟩,
        mem_substencilIdxSet_iff.mpr ⟨by omega, by omega, by omega⟩⟩⟩
/-- Geometric jump-avoidance: for `1 ≤ M ≤ R` and `StrictMono x`, `M ≤ E(R / 2)` iff for every
`xJump ∈ (x_0, x_{R - 1})` some substencil `S_r` lies wholly on one side of `xJump`. -/
theorem substencil_jump_avoidance_iff_le_outwardRound {R M : ℕ} (hM : 1 ≤ M) (hMR : M ≤ R)
    {x : Fin R → ℝ} (hx : StrictMono x) :
    (M : ℤ) ≤ CartesianMesh.outwardRound ((R : ℝ) / 2) ↔
      ∀ xJump ∈ Set.Ioo (x ⟨0, by omega⟩) (x ⟨R - 1, by omega⟩), ∃ r : Fin (R - M + 1),
        (∀ j : Fin M, substencilNodes hMR x r j ≤ xJump) ∨
          (∀ j : Fin M, xJump ≤ substencilNodes hMR x r j) := by
  rw [CartesianMesh.outwardRound_half_natCast]; refine ⟨fun hle xJump _ ↦ ?_, fun havoid ↦ ?_⟩
  · have hnat : M ≤ (R + 1) / 2 := by exact_mod_cast hle
    by_cases hcmp : x ⟨M - 1, by omega⟩ ≤ xJump
    · refine ⟨⟨0, by omega⟩, Or.inl fun j ↦ ?_⟩
      rw [substencilNodes_apply]; exact (hx.monotone (Fin.le_def.mpr (by dsimp; omega))).trans hcmp
    · push Not at hcmp; refine ⟨⟨R - M, by omega⟩, Or.inr fun j ↦ hcmp.le.trans ?_⟩
      rw [substencilNodes_apply]; exact hx.monotone (Fin.le_def.mpr (by dsimp; omega))
  · by_contra hgt; push Not at hgt; have hnat : (R + 1) / 2 < M := by exact_mod_cast hgt
    let idx : ℕ := R - M; have hidx1 : idx + 1 < R := by omega
    let xJump : ℝ := (x ⟨idx, by omega⟩ + x ⟨idx + 1, hidx1⟩) / 2
    have hstep : x ⟨idx, by omega⟩ < x ⟨idx + 1, hidx1⟩ := hx (Fin.lt_def.mpr (by dsimp; omega))
    have hx0 : x ⟨0, by omega⟩ ≤ x ⟨idx, by omega⟩ := hx.monotone (Fin.le_def.mpr (by dsimp; omega))
    have hxR : x ⟨idx + 1, hidx1⟩ ≤ x ⟨R - 1, by omega⟩ :=
      hx.monotone (Fin.le_def.mpr (by dsimp; omega))
    obtain ⟨r, hleft | hright⟩ :=
      havoid xJump ⟨by dsimp [xJump]; linarith, by dsimp [xJump]; linarith⟩
    · have hj := hleft ⟨idx + 1 - r.val, by omega⟩
      simp only [substencilNodes_apply, show r.val + (idx + 1 - r.val) = idx + 1 by omega] at hj
      dsimp [xJump] at hj; linarith
    · have hj := hright ⟨idx - r.val, by omega⟩
      simp only [substencilNodes_apply, show r.val + (idx - r.val) = idx by omega] at hj
      dsimp [xJump] at hj; linarith
end CentralOverlap

/-! ### 4. Thresholding, Contiguous Stencil, Exactness, and Affine Equivariance -/
section ThresholdExtrapolationOperator
variable {R M : ℕ}
/-- Candidate smooth nodal value `v_i = u_{i_0} + (p(x_i) - p(x_{i_0}))`. -/
def candidateVal (u : Fin R → ℝ) (i₀ : Fin R) (p : Polynomial ℝ) (x : Fin R → ℝ) (i : Fin R) : ℝ :=
  u i₀ + (p.eval (x i) - p.eval (x i₀))
lemma candidateVal_def : @candidateVal R = fun u i₀ p x i ↦ u i₀ + (p.eval (x i) - p.eval (x i₀)) :=
  by rfl
@[simp, grind =] lemma candidateVal_apply (u : Fin R → ℝ) (i₀ : Fin R) (p : Polynomial ℝ)
    (x : Fin R → ℝ) (i : Fin R) : candidateVal u i₀ p x i = u i₀ + (p.eval (x i) - p.eval (x i₀)) :=
  by rfl
lemma candidateVal_self (u : Fin R → ℝ) (i₀ : Fin R) (p : Polynomial ℝ) (x : Fin R → ℝ) :
    candidateVal u i₀ p x i₀ = u i₀ := by simp
lemma candidateVal_sub_base (u : Fin R → ℝ) (i₀ : Fin R) (p : Polynomial ℝ) (x : Fin R → ℝ)
    (i : Fin R) : candidateVal u i₀ p x i - u i₀ = p.eval (x i) - p.eval (x i₀) := by simp
/-- Derivative correction sum `D(z) = ∑ j ∈ [1, M), |(z - xBase)^j * p^{(j)}(xBase)|`. -/
noncomputable def derivCorrection (M : ℕ) (xBase : ℝ) (p : Polynomial ℝ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 M, |(z - xBase) ^ j * (Polynomial.derivative^[j] p).eval xBase|
lemma derivCorrection_def : derivCorrection = fun M xBase p z ↦
    ∑ j ∈ Finset.Ico 1 M, |(z - xBase) ^ j * (Polynomial.derivative^[j] p).eval xBase| := by rfl
@[simp, grind =] lemma derivCorrection_apply (M : ℕ) (xBase : ℝ) (p : Polynomial ℝ) (z : ℝ) :
    derivCorrection M xBase p z =
      ∑ j ∈ Finset.Ico 1 M, |(z - xBase) ^ j * (Polynomial.derivative^[j] p).eval xBase| := by rfl
theorem derivCorrection_nonneg (M : ℕ) (xBase : ℝ) (p : Polynomial ℝ) (z : ℝ) :
    0 ≤ derivCorrection M xBase p z := by
  rw [derivCorrection_apply]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
theorem derivCorrection_self (M : ℕ) (xBase : ℝ) (p : Polynomial ℝ) :
    derivCorrection M xBase p xBase = 0 := by
  rw [derivCorrection_apply]; refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [sub_self, zero_pow (Nat.one_le_iff_ne_zero.mp (Finset.mem_Ico.mp hj).1), zero_mul, abs_zero]
theorem derivCorrection_C (M : ℕ) (xBase c z : ℝ) :
    derivCorrection M xBase (Polynomial.C c) z = 0 := by
  rw [derivCorrection_apply]; refine Finset.sum_eq_zero fun j hj ↦ ?_
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp (Finset.mem_Ico.mp hj).1)
    with ⟨m, rfl⟩; simp [Function.iterate_succ_apply]
theorem derivCorrection_affine (M : ℕ) (xBase α β : ℝ) (p : Polynomial ℝ) (z : ℝ) :
    derivCorrection M xBase (Polynomial.C α * p + Polynomial.C β) z =
      |α| * derivCorrection M xBase p z := by
  rw [derivCorrection_apply, derivCorrection_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp (Finset.mem_Ico.mp hj).1)
    with ⟨m, rfl⟩
  have hiter : Polynomial.derivative^[m + 1] (Polynomial.C α * p + Polynomial.C β) =
      Polynomial.C α * Polynomial.derivative^[m + 1] p := by
    rw [Function.iterate_succ_apply, Polynomial.derivative_add, Polynomial.derivative_C, add_zero,
      ← Function.iterate_succ_apply, iterate_derivative_C_mul]
  rw [hiter, Polynomial.eval_mul, Polynomial.eval_C, ← abs_mul]; congr 1; ring
/-- Threshold-accepted index set `I_δ`. -/
noncomputable def thresholdIndexSet (M : ℕ) (δ : ℝ) (x u : Fin R → ℝ) (i₀ : Fin R)
    (p : Polynomial ℝ) : Finset (Fin R) :=
  @Finset.filter (Fin R) (fun i ↦ δ * (|u i - u i₀| + derivCorrection M (x i₀) p (x i)) ≤
    |candidateVal u i₀ p x i - u i₀| + derivCorrection M (x i₀) p (x i))
    (Classical.decPred _) Finset.univ
lemma thresholdIndexSet_def : @thresholdIndexSet R = fun M δ x u i₀ p ↦
    @Finset.filter (Fin R) (fun i ↦ δ * (|u i - u i₀| + derivCorrection M (x i₀) p (x i)) ≤
      |candidateVal u i₀ p x i - u i₀| + derivCorrection M (x i₀) p (x i))
      (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] lemma mem_thresholdIndexSet_iff {δ : ℝ} {x u : Fin R → ℝ} {i₀ i : Fin R}
    {p : Polynomial ℝ} : i ∈ thresholdIndexSet M δ x u i₀ p ↔
      δ * (|u i - u i₀| + derivCorrection M (x i₀) p (x i)) ≤
        |candidateVal u i₀ p x i - u i₀| + derivCorrection M (x i₀) p (x i) := by
  simp [thresholdIndexSet, @Finset.mem_filter]
theorem base_mem_thresholdIndexSet (M : ℕ) (δ : ℝ) (x u : Fin R → ℝ) (i₀ : Fin R)
    (p : Polynomial ℝ) : i₀ ∈ thresholdIndexSet M δ x u i₀ p := by
  rw [mem_thresholdIndexSet_iff, derivCorrection_self, candidateVal_self]; simp
theorem thresholdIndexSet_nonempty (M : ℕ) (δ : ℝ) (x u : Fin R → ℝ) (i₀ : Fin R)
    (p : Polynomial ℝ) : (thresholdIndexSet M δ x u i₀ p).Nonempty :=
  ⟨i₀, base_mem_thresholdIndexSet M δ x u i₀ p⟩
theorem thresholdIndexSet_anti (M : ℕ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (x u : Fin R → ℝ)
    (i₀ : Fin R) (p : Polynomial ℝ) :
    thresholdIndexSet M δ₂ x u i₀ p ⊆ thresholdIndexSet M δ₁ x u i₀ p := fun i hi ↦ by
  rw [mem_thresholdIndexSet_iff] at hi ⊢; exact (mul_le_mul_of_nonneg_right hδ (add_nonneg
    (abs_nonneg _) (derivCorrection_nonneg M (x i₀) p (x i)))).trans hi
/-- Maximal contiguous discrete interval inside `I : Finset (Fin R)` containing `i₀`. -/
def contiguousStencil (I : Finset (Fin R)) (i₀ : Fin R) : Finset (Fin R) :=
  Finset.univ.filter fun i : Fin R ↦ ∀ k : Fin R, min i i₀ ≤ k → k ≤ max i i₀ → k ∈ I
lemma contiguousStencil_def : @contiguousStencil R =
    fun I i₀ ↦ Finset.univ.filter fun i ↦ ∀ k, min i i₀ ≤ k → k ≤ max i i₀ → k ∈ I := by rfl
@[simp, grind =] lemma mem_contiguousStencil_iff {I : Finset (Fin R)} {i₀ i : Fin R} :
    i ∈ contiguousStencil I i₀ ↔ ∀ k, min i i₀ ≤ k → k ≤ max i i₀ → k ∈ I := by
  simp [contiguousStencil]
theorem contiguousStencil_subset (I : Finset (Fin R)) (i₀ : Fin R) : contiguousStencil I i₀ ⊆ I :=
  fun i hi ↦ (mem_contiguousStencil_iff.mp hi) i (min_le_left i i₀) (le_max_left i i₀)
theorem mem_contiguousStencil_self {I : Finset (Fin R)} {i₀ : Fin R} (hi₀ : i₀ ∈ I) :
    i₀ ∈ contiguousStencil I i₀ := mem_contiguousStencil_iff.mpr fun k h1 h2 ↦
      (le_antisymm (by simpa using h2) (by simpa using h1) : k = i₀) ▸ hi₀
/-- Discrete-interval structure and maximality of `contiguousStencil I i₀` around `i₀ ∈ I`. -/
theorem contiguousStencil_eq_Icc_and_maximal {I : Finset (Fin R)} {i₀ : Fin R} (hi₀ : i₀ ∈ I) :
    let hne : (contiguousStencil I i₀).Nonempty := ⟨i₀, mem_contiguousStencil_self hi₀⟩
    contiguousStencil I i₀ = Finset.Icc ((contiguousStencil I i₀).min' hne)
      ((contiguousStencil I i₀).max' hne) ∧ ∀ c d : Fin R, i₀ ∈ Finset.Icc c d →
        Finset.Icc c d ⊆ I → Finset.Icc c d ⊆ contiguousStencil I i₀ := by
  dsimp only; let hne : (contiguousStencil I i₀).Nonempty := ⟨i₀, mem_contiguousStencil_self hi₀⟩
  refine ⟨?_, fun c d hi₀_cd hcd i hi ↦ ?_⟩
  · ext j; simp only [Finset.mem_Icc]
    refine ⟨fun hj ↦ ⟨Finset.min'_le _ j hj, Finset.le_max' _ j hj⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
    have ha := mem_contiguousStencil_iff.mp (Finset.min'_mem (contiguousStencil I i₀) hne)
    have hb := mem_contiguousStencil_iff.mp (Finset.max'_mem (contiguousStencil I i₀) hne)
    refine mem_contiguousStencil_iff.mpr fun k hk1 hk2 ↦ ?_
    rcases le_total j i₀ with hji | hij
    · exact ha k ((min_le_of_left_le hlo).trans ((min_eq_left hji) ▸ hk1))
        (((max_eq_right hji) ▸ hk2).trans (le_max_right _ i₀))
    · exact hb k ((min_le_right _ i₀).trans ((min_eq_right hij) ▸ hk1))
        (((max_eq_left hij) ▸ hk2).trans (hhi.trans (le_max_left _ i₀)))
  · rw [Finset.mem_Icc] at hi₀_cd hi; exact mem_contiguousStencil_iff.mpr fun k hk1 hk2 ↦
      hcd (Finset.mem_Icc.mpr ⟨(le_min hi.1 hi₀_cd.1).trans hk1, hk2.trans (max_le hi.2 hi₀_cd.2)⟩)
theorem contiguousStencil_univ (i₀ : Fin R) : contiguousStencil Finset.univ i₀ = Finset.univ := by
  ext i; simp
theorem contiguousStencil_singleton (i₀ : Fin R) : contiguousStencil {i₀} i₀ = {i₀} := by
  ext i; refine ⟨fun hi ↦ contiguousStencil_subset {i₀} i₀ hi, fun hi ↦ ?_⟩
  rw [Finset.mem_singleton.mp hi]; exact mem_contiguousStencil_self (Finset.mem_singleton_self i₀)
/-- Step-5 contiguous threshold stencil inside `thresholdIndexSet` containing `i₀`. -/
noncomputable def contiguousThresholdStencil (M : ℕ) (δ : ℝ) (x u : Fin R → ℝ) (i₀ : Fin R)
    (p : Polynomial ℝ) : Finset (Fin R) := contiguousStencil (thresholdIndexSet M δ x u i₀ p) i₀
lemma contiguousThresholdStencil_def (M : ℕ) (δ : ℝ) (x u : Fin R → ℝ) (i₀ : Fin R)
    (p : Polynomial ℝ) : contiguousThresholdStencil M δ x u i₀ p =
      contiguousStencil (thresholdIndexSet M δ x u i₀ p) i₀ := by rfl
@[simp, grind =] lemma mem_contiguousThresholdStencil_iff {δ : ℝ} {x u : Fin R → ℝ} {i₀ i : Fin R}
    {p : Polynomial ℝ} : i ∈ contiguousThresholdStencil M δ x u i₀ p ↔
      ∀ k, min i i₀ ≤ k → k ≤ max i i₀ → k ∈ thresholdIndexSet M δ x u i₀ p := by
  simp [contiguousThresholdStencil]
theorem base_mem_contiguousThresholdStencil (M : ℕ) (δ : ℝ) (x u : Fin R → ℝ) (i₀ : Fin R)
    (p : Polynomial ℝ) : i₀ ∈ contiguousThresholdStencil M δ x u i₀ p ∧
      contiguousThresholdStencil M δ x u i₀ p ⊆ thresholdIndexSet M δ x u i₀ p :=
  ⟨mem_contiguousStencil_self (base_mem_thresholdIndexSet M δ x u i₀ p),
    contiguousStencil_subset _ _⟩
/-- Step-6 Lagrange stencil extrapolation `u^* = (Lagrange.interpolate S x u).eval xStar`. -/
noncomputable def lagrangeStencilExtrapolate (S : Finset (Fin R)) (x u : Fin R → ℝ) (xStar : ℝ) :
    ℝ := (Lagrange.interpolate S x u).eval xStar
lemma lagrangeStencilExtrapolate_def : @lagrangeStencilExtrapolate R =
    fun S x u xStar ↦ (Lagrange.interpolate S x u).eval xStar := by rfl
@[simp, grind =] lemma lagrangeStencilExtrapolate_apply (S : Finset (Fin R)) (x u : Fin R → ℝ)
    (xStar : ℝ) :
    lagrangeStencilExtrapolate S x u xStar = (Lagrange.interpolate S x u).eval xStar := by rfl
/-- Step-7 optional a posteriori threshold filter. -/
noncomputable def aposterioriFilter (M : ℕ) (δ' xBase uBase xStar uStar : ℝ) (p : Polynomial ℝ) :
    ℝ := if δ' * (|uStar - uBase| + derivCorrection M xBase p xStar) ≤
    |p.eval xStar - p.eval xBase| + derivCorrection M xBase p xStar then uStar else uBase
lemma aposterioriFilter_def : aposterioriFilter = fun M δ' xBase uBase xStar uStar p ↦
    if δ' * (|uStar - uBase| + derivCorrection M xBase p xStar) ≤
      |p.eval xStar - p.eval xBase| + derivCorrection M xBase p xStar then uStar else uBase := by
  rfl
@[simp, grind =] lemma aposterioriFilter_apply (M : ℕ) (δ' xBase uBase xStar uStar : ℝ)
    (p : Polynomial ℝ) : aposterioriFilter M δ' xBase uBase xStar uStar p =
      if δ' * (|uStar - uBase| + derivCorrection M xBase p xStar) ≤
        |p.eval xStar - p.eval xBase| + derivCorrection M xBase p xStar then uStar else uBase := by
  rfl
theorem aposterioriFilter_zero (M : ℕ) (xBase uBase xStar uStar : ℝ) (p : Polynomial ℝ) :
    aposterioriFilter M 0 xBase uBase xStar uStar p = uStar := by
  have hnn := add_nonneg (abs_nonneg (p.eval xStar - p.eval xBase))
    (derivCorrection_nonneg M xBase p xStar)
  rw [aposterioriFilter_apply, zero_mul]; split_ifs with h; exacts [rfl, absurd hnn h]
/-- Full seven-step threshold-based extrapolation operator. -/
noncomputable def thresholdExtrapolate (hM : 1 ≤ M) (hMR : M ≤ R) (δ δ' : ℝ) (x u : Fin R → ℝ)
    (xStar : ℝ) : ℝ :=
  let i₀ := closestNodeIdx (hM.trans hMR) x xStar
  let p := substencilPoly hMR x u (smoothestSubstencilIdx hM hMR x u)
  aposterioriFilter M δ' (x i₀) (u i₀) xStar
    (lagrangeStencilExtrapolate (contiguousThresholdStencil M δ x u i₀ p) x u xStar) p
lemma thresholdExtrapolate_def (hM : 1 ≤ M) (hMR : M ≤ R) : thresholdExtrapolate hM hMR =
    fun δ δ' x u xStar ↦ let i₀ := closestNodeIdx (hM.trans hMR) x xStar
      let p := substencilPoly hMR x u (smoothestSubstencilIdx hM hMR x u)
      aposterioriFilter M δ' (x i₀) (u i₀) xStar
        (lagrangeStencilExtrapolate (contiguousThresholdStencil M δ x u i₀ p) x u xStar) p := by rfl
@[simp, grind =] lemma thresholdExtrapolate_apply (hM : 1 ≤ M) (hMR : M ≤ R) (δ δ' : ℝ)
    (x u : Fin R → ℝ) (xStar : ℝ) : thresholdExtrapolate hM hMR δ δ' x u xStar =
      aposterioriFilter M δ' (x (closestNodeIdx (hM.trans hMR) x xStar))
        (u (closestNodeIdx (hM.trans hMR) x xStar)) xStar (lagrangeStencilExtrapolate
          (contiguousThresholdStencil M δ x u (closestNodeIdx (hM.trans hMR) x xStar)
            (substencilPoly hMR x u (smoothestSubstencilIdx hM hMR x u))) x u xStar)
        (substencilPoly hMR x u (smoothestSubstencilIdx hM hMR x u)) := by rfl
/-- Polynomial exactness on polynomials `P` of degree `< M`. -/
theorem thresholdExtrapolate_eval_poly_of_natDegree_lt (hM : 1 ≤ M) (hMR : M ≤ R) {δ δ' : ℝ}
    (hδ : δ ≤ 1) (hδ' : δ' ≤ 1) {x u : Fin R → ℝ} (hx : StrictMono x) {P : Polynomial ℝ}
    (hdeg : P.natDegree < M) (hu : ∀ i : Fin R, u i = P.eval (x i)) (xStar : ℝ) :
    let i₀ := closestNodeIdx (hM.trans hMR) x xStar
    (∀ i : Fin R, candidateVal u i₀ P x i = u i) ∧ thresholdIndexSet M δ x u i₀ P = Finset.univ ∧
      contiguousThresholdStencil M δ x u i₀ P = Finset.univ ∧
      lagrangeStencilExtrapolate Finset.univ x u xStar = P.eval xStar ∧
      thresholdExtrapolate hM hMR δ δ' x u xStar = P.eval xStar := by
  dsimp only; let i₀ := closestNodeIdx (hM.trans hMR) x xStar
  have hp := substencilPoly_eq_of_eval_eq hMR hx hdeg hu (smoothestSubstencilIdx hM hMR x u)
  have hcand : ∀ i : Fin R, candidateVal u i₀ P x i = u i := fun i ↦ by
    rw [candidateVal_apply, hu i₀, hu i]; ring
  have hset : thresholdIndexSet M δ x u i₀ P = Finset.univ := by
    ext i; simp only [mem_thresholdIndexSet_iff, Finset.mem_univ, iff_true, hcand i]
    exact mul_le_of_le_one_left (add_nonneg (abs_nonneg _)
      (derivCorrection_nonneg M (x i₀) P (x i))) hδ
  have hcontig : contiguousThresholdStencil M δ x u i₀ P = Finset.univ := by
    rw [contiguousThresholdStencil_def, hset, contiguousStencil_univ]
  have hPdeg : P.degree < (Finset.univ : Finset (Fin R)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (hdeg.trans_le hMR))
  have huStar : lagrangeStencilExtrapolate Finset.univ x u xStar = P.eval xStar := by
    rw [lagrangeStencilExtrapolate_apply, funext hu,
      ← Lagrange.eq_interpolate hx.injective.injOn hPdeg]
  have hcond := mul_le_of_le_one_left (add_nonneg (abs_nonneg (P.eval xStar - P.eval (x i₀)))
    (derivCorrection_nonneg M (x i₀) P xStar)) hδ'
  refine ⟨hcand, hset, hcontig, huStar, ?_⟩
  rw [thresholdExtrapolate_apply, hp, hcontig, huStar, aposterioriFilter_apply, hu i₀]
  split_ifs with h; exacts [rfl, absurd hcond h]
private lemma affine_threshold_iff {α : ℝ} (hα : α ≠ 0) (γ β a b c d D : ℝ) :
    γ * (|(α * a + β) - (α * b + β)| + |α| * D) ≤ |(α * c + β) - (α * d + β)| + |α| * D ↔
      γ * (|a - b| + D) ≤ |c - d| + D := by
  have habs : 0 < |α| := abs_pos.mpr hα
  rw [show (α * a + β) - (α * b + β) = α * (a - b) by ring,
    show (α * c + β) - (α * d + β) = α * (c - d) by ring, abs_mul, abs_mul, ← mul_add, ← mul_add,
    ← mul_assoc, mul_comm γ |α|, mul_assoc]
  exact ⟨fun h ↦ le_of_mul_le_mul_left h habs, fun h ↦ mul_le_mul_of_nonneg_left h habs.le⟩
/-- Scale-and-shift invariance of stencil selection and affine equivariance (`α ≠ 0`). -/
theorem thresholdExtrapolate_affine_equivariant (hM : 1 ≤ M) (hMR : M ≤ R) (δ δ' : ℝ)
    {x : Fin R → ℝ} (hx : StrictMono x) (u : Fin R → ℝ) {α : ℝ} (hα : α ≠ 0) (β xStar : ℝ) :
    let i₀ := closestNodeIdx (hM.trans hMR) x xStar; let r₀ := smoothestSubstencilIdx hM hMR x u
    let p := substencilPoly hMR x u r₀; let u' : Fin R → ℝ := fun i ↦ α * u i + β
    let p' := substencilPoly hMR x u' r₀
    smoothestSubstencilIdx hM hMR x u' = r₀ ∧
      thresholdIndexSet M δ x u' i₀ p' = thresholdIndexSet M δ x u i₀ p ∧
      contiguousThresholdStencil M δ x u' i₀ p' = contiguousThresholdStencil M δ x u i₀ p ∧
      thresholdExtrapolate hM hMR δ δ' x u' xStar =
        α * thresholdExtrapolate hM hMR δ δ' x u xStar + β := by
  dsimp only; let i₀ := closestNodeIdx (hM.trans hMR) x xStar
  let r₀ := smoothestSubstencilIdx hM hMR x u
  let p := substencilPoly hMR x u r₀; let u' : Fin R → ℝ := fun i ↦ α * u i + β
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hsm_iff : ∀ r, IsSmoothestSubstencil hM hMR x u' r ↔ IsSmoothestSubstencil hM hMR x u r :=
    fun r ↦ by
      have hind : ∀ s, substencilIndicator hM hMR x u' s =
          α ^ 2 * substencilIndicator hM hMR x u s := fun s ↦ by
        rw [substencilIndicator_apply, substencilPoly_affine hM hMR hx u α β s,
          polySmoothnessIndicator_add_C, ← Polynomial.smul_eq_C_mul, polySmoothnessIndicator_smul,
          substencilIndicator_apply]
      simp only [isSmoothestSubstencil_iff, hind]
      exact ⟨fun h s ↦ le_of_mul_le_mul_left (h s) hα2,
        fun h s ↦ mul_le_mul_of_nonneg_left (h s) hα2.le⟩
  have hr₀_eq : smoothestSubstencilIdx hM hMR x u' = r₀ := le_antisymm
    (smoothestSubstencilIdx_le_of_isSmoothest hM hMR
      ((hsm_iff r₀).mpr (isSmoothestSubstencil_smoothestSubstencilIdx hM hMR x u)))
    (smoothestSubstencilIdx_le_of_isSmoothest hM hMR
      ((hsm_iff _).mp (isSmoothestSubstencil_smoothestSubstencilIdx hM hMR x u')))
  have hp' : substencilPoly hMR x u' r₀ = Polynomial.C α * p + Polynomial.C β :=
    substencilPoly_affine hM hMR hx u α β r₀
  have hset_eq : thresholdIndexSet M δ x u' i₀ (substencilPoly hMR x u' r₀) =
      thresholdIndexSet M δ x u i₀ p := by
    ext i; simp only [mem_thresholdIndexSet_iff, hp', derivCorrection_affine, candidateVal_sub_base,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, u']
    exact affine_threshold_iff hα δ β _ _ _ _ _
  have hcontig_eq : contiguousThresholdStencil M δ x u' i₀ (substencilPoly hMR x u' r₀) =
      contiguousThresholdStencil M δ x u i₀ p := by
    rw [contiguousThresholdStencil_def, contiguousThresholdStencil_def, hset_eq]
  let S := contiguousThresholdStencil M δ x u i₀ p
  have huStar_eq : lagrangeStencilExtrapolate S x u' xStar =
      α * lagrangeStencilExtrapolate S x u xStar + β := by
    rw [lagrangeStencilExtrapolate_apply, lagrangeStencilExtrapolate_apply,
      show u' = α • u + β • (1 : Fin R → ℝ) by ext i; simp [u', smul_eq_mul], map_add, map_smul,
      map_smul, Lagrange.interpolate_one hx.injective.injOn
        ⟨i₀, (base_mem_contiguousThresholdStencil M δ x u i₀ p).1⟩, Polynomial.eval_add,
      Polynomial.eval_smul, Polynomial.eval_smul, Polynomial.eval_one, smul_eq_mul, smul_eq_mul,
      mul_one]
  refine ⟨hr₀_eq, hset_eq, hcontig_eq, ?_⟩
  rw [thresholdExtrapolate_apply, thresholdExtrapolate_apply, hr₀_eq, hcontig_eq]
  change aposterioriFilter M δ' (x i₀) (u' i₀) xStar (lagrangeStencilExtrapolate S x u' xStar)
      (substencilPoly hMR x u' r₀) =
    α * aposterioriFilter M δ' (x i₀) (u i₀) xStar (lagrangeStencilExtrapolate S x u xStar) p + β
  rw [huStar_eq, hp', aposterioriFilter_apply, aposterioriFilter_apply, derivCorrection_affine]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, u',
    affine_threshold_iff hα δ' β]; split_ifs <;> rfl
end ThresholdExtrapolationOperator

/-! ### 5. Worked Five-Point Step-Discontinuity Analysis -/
section WorkedStepExample
/-- Five-step verification of threshold extrapolation on `stepHalf` over `enoMotivationNodes`. -/
theorem thresholdExtrapolate_stepHalf_worked_example {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (δ' : ℝ) :
    let hM : 1 ≤ 3 := by decide
    let hMR : 3 ≤ 5 := by decide
    let u : Fin 5 → ℝ := fun i ↦ stepHalf (enoMotivationNodes i)
    closestNodeIdx (hM.trans hMR) enoMotivationNodes (-1) = 0 ∧
      (∀ r : Fin 3, IsSmoothestSubstencil hM hMR enoMotivationNodes u r ↔ (r = 1 ∨ r = 2)) ∧
      smoothestSubstencilIdx hM hMR enoMotivationNodes u = 1 ∧
      substencilPoly hMR enoMotivationNodes u 1 = 1 ∧
      (∀ i : Fin 5, candidateVal u 0 1 enoMotivationNodes i = 0) ∧
      (∀ z : ℝ, derivCorrection 3 0 1 z = 0) ∧
      thresholdIndexSet 3 δ enoMotivationNodes u 0 1 = {0} ∧
      contiguousThresholdStencil 3 δ enoMotivationNodes u 0 1 = {0} ∧
      lagrangeStencilExtrapolate {0} enoMotivationNodes u (-1) = 0 ∧
      thresholdExtrapolate hM hMR δ δ' enoMotivationNodes u (-1) = stepHalf (-1) := by
  dsimp only
  let hM : 1 ≤ 3 := by decide
  let hMR : 3 ≤ 5 := by decide
  let u : Fin 5 → ℝ := fun i ↦ stepHalf (enoMotivationNodes i)
  have hu0 : u 0 = 0 := stepHalf_of_lt (by simp only [enoMotivationNodes_apply]; norm_num)
  have hu_pos : ∀ i : Fin 5, i ≠ 0 → u i = 1 := fun i hi ↦ stepHalf_of_ge (by
    have hge1 : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hi (Fin.ext h0)
    simp only [enoMotivationNodes_apply]; linarith [show (1 : ℝ) ≤ i.val by exact_mod_cast hge1])
  have hi₀ : closestNodeIdx (hM.trans hMR) enoMotivationNodes (-1) = 0 :=
    closestNodeIdx_eq_zero_of_le_first (hM.trans hMR) strictMono_enoMotivationNodes (by simp)
  have hsub_eq : ∀ r : Fin 3, substencilPoly hMR enoMotivationNodes u r =
      Lagrange.interpolate Finset.univ (enoSubstencil r) (stepHalf ∘ enoSubstencil r) := fun r ↦ by
    rw [substencilPoly_apply, show substencilNodes hMR enoMotivationNodes r = enoSubstencil r by
      ext j; simp, show substencilValues hMR u r = stepHalf ∘ enoSubstencil r by ext j; simp [u]]
  rcases interpolate_enoSubstencil_stepHalf with ⟨hp1_raw, hp2_raw⟩
  have hp1 : substencilPoly hMR enoMotivationNodes u 1 = 1 := (hsub_eq 1).trans hp1_raw
  have hind1 : substencilIndicator hM hMR enoMotivationNodes u 1 = 0 := by
    rw [substencilIndicator_apply, hp1, ← Polynomial.C_1, polySmoothnessIndicator_C]
  have hind2 : substencilIndicator hM hMR enoMotivationNodes u 2 = 0 := by
    rw [substencilIndicator_apply, (hsub_eq 2).trans hp2_raw, ← Polynomial.C_1,
      polySmoothnessIndicator_C]
  have hind_nn : ∀ s : Fin 3, 0 ≤ substencilIndicator hM hMR enoMotivationNodes u s := fun s ↦ by
    rw [substencilIndicator_apply]; exact polySmoothnessIndicator_nonneg 3
      (strictMono_enoMotivationNodes.monotone (Fin.le_def.mpr (by dsimp; omega))) _
  have hind0_pos : 0 < substencilIndicator hM hMR enoMotivationNodes u 0 := by
    refine lt_of_le_of_ne (hind_nn 0) fun hzero ↦ ?_; rw [substencilIndicator_apply] at hzero
    have hdeg0 := (polySmoothnessIndicator_eq_zero_iff (by decide : 2 ≤ 3)
      (by simp : enoMotivationNodes 0 < enoMotivationNodes 2)).mp hzero.symm
    have he0 := eval_substencilPoly_at_node hMR strictMono_enoMotivationNodes u 0 0
    have he1 := eval_substencilPoly_at_node hMR strictMono_enoMotivationNodes u 0 1
    rw [Polynomial.eq_C_of_natDegree_le_zero hdeg0, Polynomial.eval_C] at he0 he1
    exact one_ne_zero ((hu_pos 1 (by decide)).symm.trans (he1.symm.trans (he0.trans hu0)))
  have hsm_iff : ∀ r : Fin 3,
      IsSmoothestSubstencil hM hMR enoMotivationNodes u r ↔ (r = 1 ∨ r = 2) := fun r ↦ by
    fin_cases r <;> dsimp only
    · refine ⟨fun hall ↦ absurd (isSmoothestSubstencil_iff.mp hall 1) ?_,
        fun h ↦ by cases h <;> contradiction⟩
      change ¬ substencilIndicator hM hMR enoMotivationNodes u 0 ≤ _; linarith
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ isSmoothestSubstencil_iff.mpr fun s ↦ by
        change substencilIndicator hM hMR enoMotivationNodes u 1 ≤ _; linarith [hind_nn s]⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ isSmoothestSubstencil_iff.mpr fun s ↦ by
        change substencilIndicator hM hMR enoMotivationNodes u 2 ≤ _; linarith [hind_nn s]⟩
  have hr₀ : smoothestSubstencilIdx hM hMR enoMotivationNodes u = 1 :=
    ((hsm_iff _).mp (isSmoothestSubstencil_smoothestSubstencilIdx hM hMR enoMotivationNodes u)).elim
      id fun h2 ↦ absurd (h2 ▸ smoothestSubstencilIdx_le_of_isSmoothest hM hMR
        ((hsm_iff 1).mpr (Or.inl rfl))) (by decide)
  have hcand : ∀ i : Fin 5, candidateVal u 0 1 enoMotivationNodes i = 0 := fun i ↦ by
    rw [candidateVal_apply, hu0]; simp
  have hderiv : ∀ z : ℝ, derivCorrection 3 0 1 z = 0 :=
    fun z ↦ by simpa using derivCorrection_C 3 0 1 z
  have hset : thresholdIndexSet 3 δ enoMotivationNodes u 0 1 = {0} := by
    ext i; rw [mem_thresholdIndexSet_iff, Finset.mem_singleton, enoMotivationNodes_apply,
      Fin.val_zero, Nat.cast_zero, hderiv, hcand i, hu0, sub_zero, sub_zero, abs_zero, zero_add,
      add_zero]
    by_cases hi : i = 0
    · subst hi; rw [hu0, abs_zero, mul_zero]; simp
    · rw [hu_pos i hi, abs_one, mul_one]; exact ⟨fun h ↦ absurd h hδ.1.not_ge, fun h ↦ absurd h hi⟩
  have hcontig : contiguousThresholdStencil 3 δ enoMotivationNodes u 0 1 = {0} := by
    rw [contiguousThresholdStencil_def, hset, contiguousStencil_singleton]
  have huStar : lagrangeStencilExtrapolate {0} enoMotivationNodes u (-1) = 0 := by
    rw [lagrangeStencilExtrapolate_apply, Lagrange.interpolate_singleton, Polynomial.eval_C, hu0]
  refine ⟨hi₀, hsm_iff, hr₀, hp1, hcand, hderiv, hset, hcontig, huStar, ?_⟩
  rw [thresholdExtrapolate_apply, hi₀, hr₀, hp1, hcontig, huStar, aposterioriFilter_apply,
    enoMotivationNodes_apply, Fin.val_zero, Nat.cast_zero, hderiv,
    stepHalf_of_lt (by norm_num : (0 : ℝ) < 1 / 2),
    stepHalf_of_lt (by norm_num : (-1 : ℝ) < 1 / 2)]; simp
end WorkedStepExample
end Papers.arxiv_2501_17103.Extrapolation
