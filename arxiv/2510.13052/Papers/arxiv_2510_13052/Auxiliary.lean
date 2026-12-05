module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Faraz Ul Abrar, Nicolò Michelusi,
   Erik G. Larsson, "Time-Varying Optimization for Streaming Data Via Temporal Weighting",
   arXiv:2510.13052 (v1), https://arxiv.org/abs/2510.13052v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Auxiliary Analytical Lemmas for Time-Varying Streaming Optimization

This module formalizes the appendix building blocks of Abrar, Michelusi, and Larsson
(`arXiv:2510.13052v1`) together with convex-combination preservation of `L`-smoothness and
`μ`-strong convexity on real inner product spaces.

## Main declarations

* `Papers.arxiv_2510_13052.hasLipschitzGrad_sum`,
  `Papers.arxiv_2510_13052.strongConvexOn_sum`: preservation of `TauCeti.HasLipschitzGrad` and
  `StrongConvexOn` under finite convex combinations.
* `Papers.arxiv_2510_13052.gradStep_contraction`: `(1 - η * μ)` contraction of the gradient
  descent step `x ↦ x - η • gradient g x` for `0 < η ≤ 2 / (μ + L)`.
* `Papers.arxiv_2510_13052.meanHessian_exists_matrix`: existence of a real symmetric positive
  definite matrix `A` with eigenvalues in `[μ, L]` satisfying
  `gradient g y - gradient g x = A (y - x)`.
* `Papers.arxiv_2510_13052.tendsto_affineRecurrence`: convergence of `x_{t+1} = α * x_t + b_t` to
  `b* / (1 - α)` when `0 ≤ α < 1` and `b_t → b*`.

## Source correspondence

* `main.tex` (`arXiv:2510.13052v1`), Appendix:
  - `\label{lemma:MHT}`: `meanHessian_exists_matrix`, `gradStep_contraction`.
  - `\label{lemma:convergent_seq}`: `tendsto_affineRecurrence`.
  - `\label{ass:smooth_sc}` (convex-combination inheritance for `F_t`): `hasLipschitzGrad_sum`,
    `strongConvexOn_sum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_13052

open Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped BigOperators InnerProductSpace Matrix NNReal

section ConvexCombinations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasFDerivAt_finset_sum {ι : Type*} (s : Finset ι) {w : ι → ℝ} {f : ι → E → ℝ}
    {g : ι → E → E}
    (hf : ∀ i ∈ s, ∀ x : E, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) (x : E) :
    HasFDerivAt (fun z ↦ ∑ i ∈ s, w i * f i z)
      (innerSL ℝ (∑ i ∈ s, w i • g i x)) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasFDerivAt_const (0 : ℝ) x
  | @insert a s ha ih =>
    have h0 : HasFDerivAt (f a) (innerSL ℝ (g a x)) x := hf a (Finset.mem_insert_self a s) x
    have hfa : HasFDerivAt (fun z ↦ w a * f a z) (w a • innerSL ℝ (g a x)) x :=
      h0.const_mul (w a)
    have hfs : HasFDerivAt (fun z ↦ ∑ i ∈ s, w i * f i z)
        (innerSL ℝ (∑ i ∈ s, w i • g i x)) x :=
      ih (fun i hi z ↦ hf i (Finset.mem_insert_of_mem hi) z)
    have hsum : (fun z ↦ ∑ i ∈ insert a s, w i * f i z) =
        (fun z ↦ w a * f a z + ∑ i ∈ s, w i * f i z) := by
      ext z
      rw [Finset.sum_insert ha]
    rw [hsum, Finset.sum_insert ha, map_add, map_smul]
    exact hfa.add hfs

/-- A nonnegative weighted sum of `L`-smooth functions with weights summing to `1` is `L`-smooth
with gradient equal to the weighted sum of gradients. -/
theorem hasLipschitzGrad_sum [CompleteSpace E] {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    {f : ι → E → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hf : ∀ i ∈ s, TauCeti.HasLipschitzGrad L (f i) (gradient (f i))) :
    TauCeti.HasLipschitzGrad L (fun x ↦ ∑ i ∈ s, w i * f i x)
      (fun x ↦ ∑ i ∈ s, w i • gradient (f i) x) := by
  refine ⟨hL, fun x ↦ hasFDerivAt_finset_sum s (fun i hi z ↦ (hf i hi).hasFDerivAt z) x,
    fun x y ↦ ?_⟩
  calc
    ‖(∑ i ∈ s, w i • gradient (f i) x) - (∑ i ∈ s, w i • gradient (f i) y)‖
      = ‖∑ i ∈ s, w i • (gradient (f i) x - gradient (f i) y)‖ := by
        rw [← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_sub]
    _ ≤ ∑ i ∈ s, ‖w i • (gradient (f i) x - gradient (f i) y)‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, w i * ‖gradient (f i) x - gradient (f i) y‖ := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hw0 i hi)]
    _ ≤ ∑ i ∈ s, w i * (L * ‖x - y‖) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact mul_le_mul_of_nonneg_left ((hf i hi).lipschitz x y) (hw0 i hi)
    _ = (∑ i ∈ s, w i) * (L * ‖x - y‖) := by rw [← Finset.sum_mul]
    _ = L * ‖x - y‖ := by rw [hw1, one_mul]

/-- The gradient of a finite weighted sum of everywhere-differentiable functions equals the
weighted sum of their gradients. -/
theorem gradient_sum [CompleteSpace E] {ι : Type*} (s : Finset ι) {w : ι → ℝ} {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ∀ x : E, DifferentiableAt ℝ (f i) x) (x : E) :
    gradient (fun z ↦ ∑ i ∈ s, w i * f i z) x = ∑ i ∈ s, w i • gradient (f i) x := by
  have hg : HasGradientAt (fun z ↦ ∑ i ∈ s, w i * f i z) (∑ i ∈ s, w i • gradient (f i) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    exact hasFDerivAt_finset_sum s
      (fun i hi z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf i hi z).hasGradientAt) x
  exact hg.gradient

/-- A nonnegative weighted sum of `μ`-strongly convex functions on `Set.univ` with weights summing
to `1` is `μ`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_sum {ι : Type*} (s : Finset ι) {w : ι → ℝ} {f : ι → E → ℝ} {μ : ℝ}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hf : ∀ i ∈ s, StrongConvexOn univ μ (f i)) :
    StrongConvexOn univ μ (fun x ↦ ∑ i ∈ s, w i * f i x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  calc
    ∑ i ∈ s, w i * f i (a • x + b • y)
      ≤ ∑ i ∈ s, w i * (a * f i x + b * f i y - a * b * (μ / 2 * ‖x - y‖ ^ 2)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hci := (hf i hi).2 (mem_univ x) (mem_univ y) ha hb hab
        simp only [smul_eq_mul] at hci
        exact mul_le_mul_of_nonneg_left hci (hw0 i hi)
    _ = a * (∑ i ∈ s, w i * f i x) + b * (∑ i ∈ s, w i * f i y) -
          (∑ i ∈ s, w i) * (a * b * (μ / 2 * ‖x - y‖ ^ 2)) := by
        simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul]
        congr 1
        congr 1 <;>
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = a * (∑ i ∈ s, w i * f i x) + b * (∑ i ∈ s, w i * f i y) -
          a * b * (μ / 2 * ‖x - y‖ ^ 2) := by rw [hw1, one_mul]

end ConvexCombinations

section MeanHessianAndContraction

/-- **Gradient-step contraction** (second conclusion of `\label{lemma:MHT}`): for `0 < μ`, `0 < L`,
`0 < η ≤ 2 / (μ + L)`, and any `μ`-strongly convex, `L`-smooth function `g` on a real Hilbert
space `E`, one gradient descent step contracts distances by at least `1 - η * μ`. -/
theorem gradStep_contraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ L η : ℝ} {g : E → ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L))
    (hconv : StrongConvexOn univ μ g) (hsmooth : TauCeti.HasLipschitzGrad L g (gradient g))
    (x y : E) :
    ‖y - x - η • (gradient g y - gradient g x)‖ ≤ (1 - η * μ) * ‖y - x‖ := by
  have hstep : y - x - η • (gradient g y - gradient g x) =
      (y - η • gradient g y) - (x - η • gradient g x) := by
    rw [smul_sub]
    abel
  rw [hstep]
  by_cases hsub : Subsingleton E
  · rw [Subsingleton.elim x y]
    simp
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.1 hsub
    simpa [mul_comm η μ] using
      TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad_of_nontrivial
        hμ hL hconv hsmooth hη0.le hη y x

private lemma spectrum_diagonal_real {d : ℕ} (D : Fin d → ℝ) :
    spectrum ℝ (Matrix.diagonal D) ⊆ Set.range D := by
  intro r hr
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.smul_one_eq_diagonal] at hr
  have hdiag : Matrix.diagonal (fun _ : Fin d ↦ r) - Matrix.diagonal D =
      Matrix.diagonal fun i ↦ r - D i := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.isUnit_diagonal, Pi.isUnit_iff, not_forall] at hr
  obtain ⟨i, hi⟩ := hr
  rw [isUnit_iff_ne_zero, not_not] at hi
  exact ⟨i, (sub_eq_zero.mp hi).symm⟩

private lemma exists_unitary_diagonal_matrix {d : ℕ} {μ L : ℝ} (hμ : 0 < μ)
    (U : Matrix.unitaryGroup (Fin d) ℝ) (D : Fin d → ℝ)
    (hD_low : ∀ i, μ ≤ D i) (hD_high : ∀ i, D i ≤ L) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, A.IsHermitian ∧ A.PosDef ∧
      (∀ i : Fin d, ∃ hA : A.IsHermitian, hA.eigenvalues i ∈ Set.Icc μ L) ∧
      A = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal D *
        star (U : Matrix (Fin d) (Fin d) ℝ) := by
  let Umat : Matrix (Fin d) (Fin d) ℝ := U
  let A : Matrix (Fin d) (Fin d) ℝ := Umat * Matrix.diagonal D * star Umat
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
    have hD_star : star (Matrix.diagonal D) = Matrix.diagonal D := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.star_apply, hij, Ne.symm]
    simp [A, mul_assoc, hD_star]
  have hD_pos : (Matrix.diagonal D).PosDef := by
    refine ⟨Matrix.isHermitian_diagonal _, fun x hx ↦ ?_⟩
    have hne : x.support.Nonempty := Finsupp.support_nonempty_iff.mpr hx
    have hsum_eq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Matrix.diagonal D i j * xj) =
        ∑ i ∈ x.support, D i * (x i) ^ 2 := by
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_eq_single i (fun j _ hji ↦ by simp [Matrix.diagonal_apply_ne _ hji.symm])
        (fun _ ↦ by simp)]
      simp only [star_trivial, Matrix.diagonal_apply_eq, sq]
      ring
    rw [hsum_eq]
    refine Finset.sum_pos (fun i hi ↦ ?_) hne
    have hxi : x i ≠ 0 := Finsupp.mem_support_iff.mp hi
    exact mul_pos (hμ.trans_le (hD_low i)) (sq_pos_of_ne_zero hxi)
  have hU_inj : Function.Injective (fun v ↦ v ᵥ* Umat) := by
    intro v₁ v₂ hv
    have hv' : (v₁ ᵥ* Umat) ᵥ* star Umat = (v₂ ᵥ* Umat) ᵥ* star Umat :=
      congrArg (· ᵥ* star Umat) hv
    simpa [Umat, Matrix.vecMul_vecMul] using hv'
  have hA_pos : A.PosDef := hD_pos.mul_mul_conjTranspose_same hU_inj
  have hspec_eq : spectrum ℝ A = spectrum ℝ (Matrix.diagonal D) :=
    AlgEquiv.spectrum_eq (Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) U)
      (Matrix.diagonal D)
  refine ⟨A, hA_herm, hA_pos, fun i ↦ ⟨hA_herm, ?_⟩, rfl⟩
  have hmem := hA_herm.eigenvalues_mem_spectrum_real i
  rw [hspec_eq] at hmem
  obtain ⟨j, hj⟩ := spectrum_diagonal_real D hmem
  exact hj ▸ ⟨hD_low j, hD_high j⟩

private lemma exists_two_by_two_eigenvalues {μ L v₀ v₁ : ℝ} (hμL : μ ≤ L)
    (hnes : (v₀ - μ) * (L - v₀) ≥ v₁ ^ 2) :
    ∃ (l₀ l₁ c s : ℝ),
      l₀ ∈ Set.Icc μ L ∧ l₁ ∈ Set.Icc μ L ∧ c ^ 2 + s ^ 2 = 1 ∧
      l₀ * c ^ 2 + l₁ * s ^ 2 = v₀ ∧ (l₀ - l₁) * c * s = v₁ := by
  let disc : ℝ := (μ + L - 2 * v₀) ^ 2 + 4 * v₁ ^ 2
  have hdisc_nonneg : 0 ≤ disc := by positivity
  have hdisc_le : disc ≤ (L - μ) ^ 2 := by
    dsimp only [disc]
    nlinarith
  let r : ℝ := Real.sqrt disc
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = disc := Real.sq_sqrt hdisc_nonneg
  have hr_le : r ≤ L - μ := by
    have hsq : r ^ 2 ≤ (L - μ) ^ 2 := hr_sq.le.trans hdisc_le
    nlinarith [sub_nonneg.mpr hμL]
  let l₀ : ℝ := (μ + L + r) / 2
  let l₁ : ℝ := (μ + L - r) / 2
  have hl₀_mem : l₀ ∈ Set.Icc μ L := ⟨by dsimp [l₀]; linarith, by dsimp [l₀]; linarith⟩
  have hl₁_mem : l₁ ∈ Set.Icc μ L := ⟨by dsimp [l₁]; linarith, by dsimp [l₁]; linarith⟩
  by_cases hv₁ : v₁ = 0
  · subst hv₁
    have hcases : (v₀ ≤ (μ + L) / 2 ∧ r = μ + L - 2 * v₀) ∨
        ((μ + L) / 2 < v₀ ∧ r = 2 * v₀ - (μ + L)) := by
      have hdisc0 : disc = (μ + L - 2 * v₀) ^ 2 := by simp [disc]
      by_cases hle : v₀ ≤ (μ + L) / 2
      · left
        refine ⟨hle, ?_⟩
        rw [show r = Real.sqrt disc from rfl, hdisc0, Real.sqrt_sq (by linarith)]
      · push Not at hle
        right
        refine ⟨hle, ?_⟩
        rw [show r = Real.sqrt disc from rfl, hdisc0,
          show (μ + L - 2 * v₀) ^ 2 = (2 * v₀ - (μ + L)) ^ 2 by ring,
          Real.sqrt_sq (by linarith)]
    rcases hcases with ⟨_, hr_eq⟩ | ⟨_, hr_eq⟩
    · refine ⟨l₀, l₁, 0, 1, hl₀_mem, hl₁_mem, by norm_num, ?_, by ring⟩
      dsimp [l₁]; linarith
    · refine ⟨l₀, l₁, 1, 0, hl₀_mem, hl₁_mem, by norm_num, ?_, by ring⟩
      dsimp [l₀]; linarith
  · have hr_pos : 0 < r := by
      have hdisc_pos : 0 < disc := by
        have hv₁_pos : 0 < v₁ ^ 2 := sq_pos_of_ne_zero hv₁
        dsimp [disc]
        nlinarith [sq_nonneg (μ + L - 2 * v₀)]
      exact Real.sqrt_pos.mpr hdisc_pos
    let diff : ℝ := μ + L - 2 * v₀
    have hdiff_lt_r : |diff| < r := by
      have hsq_lt : diff ^ 2 < r ^ 2 := by
        rw [hr_sq]
        have hv₁_pos : 0 < v₁ ^ 2 := sq_pos_of_ne_zero hv₁
        dsimp [disc, diff]; linarith
      have habs : |diff| < |r| := sq_lt_sq.mp hsq_lt
      rwa [abs_of_pos hr_pos] at habs
    have h1_pos : 0 < 1 - diff / r := by
      have hlt : diff / r < 1 := (div_lt_one hr_pos).mpr ((le_abs_self diff).trans_lt hdiff_lt_r)
      linarith
    have h2_pos : 0 < 1 + diff / r := by
      have hgt : -1 < diff / r := by
        rw [lt_div_iff₀ hr_pos]
        linarith [(abs_lt.mp hdiff_lt_r).1]
      linarith
    let c : ℝ := Real.sqrt ((1 - diff / r) / 2)
    let s : ℝ := if 0 ≤ v₁ then Real.sqrt ((1 + diff / r) / 2)
      else -Real.sqrt ((1 + diff / r) / 2)
    have hc_sq : c ^ 2 = (1 - diff / r) / 2 := Real.sq_sqrt (by positivity)
    have hs_sq : s ^ 2 = (1 + diff / r) / 2 := by
      dsimp only [s]
      split_ifs with h
      · exact Real.sq_sqrt (by positivity)
      · rw [neg_sq]
        exact Real.sq_sqrt (by positivity)
    have hcs_one : c ^ 2 + s ^ 2 = 1 := by linarith
    have hcs_prod : c * s = v₁ / r := by
      have hprod_sq : (c * s) ^ 2 = (v₁ / r) ^ 2 := by
        calc
          (c * s) ^ 2 = c ^ 2 * s ^ 2 := by ring
          _ = ((1 - diff / r) / 2) * ((1 + diff / r) / 2) := by rw [hc_sq, hs_sq]
          _ = (r ^ 2 - diff ^ 2) / (4 * r ^ 2) := by field_simp [hr_pos.ne']; ring
          _ = (4 * v₁ ^ 2) / (4 * r ^ 2) := by rw [hr_sq]; dsimp [disc, diff]; ring
          _ = (v₁ / r) ^ 2 := by field_simp [hr_pos.ne']
      have hsign : (0 ≤ c * s ∧ 0 ≤ v₁ / r) ∨ (c * s < 0 ∧ v₁ / r < 0) := by
        have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
        by_cases hv1_nonneg : 0 ≤ v₁
        · left
          have hs_nonneg : 0 ≤ s := by
            dsimp only [s]
            simp only [hv1_nonneg, ↓reduceIte]
            positivity
          exact ⟨mul_nonneg hc_pos.le hs_nonneg, div_nonneg hv1_nonneg hr_pos.le⟩
        · push Not at hv1_nonneg
          right
          have hs_neg : s < 0 := by
            dsimp only [s]
            simp only [not_le.mpr hv1_nonneg, ↓reduceIte, Left.neg_neg_iff]
            exact Real.sqrt_pos.mpr (by positivity)
          exact ⟨mul_neg_of_pos_of_neg hc_pos hs_neg, div_neg_of_neg_of_pos hv1_nonneg hr_pos⟩
      rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · nlinarith
      · nlinarith
    refine ⟨l₀, l₁, c, s, hl₀_mem, hl₁_mem, hcs_one, ?_, ?_⟩
    · have hl_diff : l₀ - l₁ = r := by dsimp [l₀, l₁]; ring
      have hl_sum : l₀ + l₁ = μ + L := by dsimp [l₀, l₁]; ring
      calc
        l₀ * c ^ 2 + l₁ * s ^ 2
          = (l₀ + l₁) / 2 * (c ^ 2 + s ^ 2) + (l₀ - l₁) / 2 * (c ^ 2 - s ^ 2) := by ring
        _ = (μ + L) / 2 * 1 + r / 2 * (-diff / r) := by
          rw [hl_sum, hcs_one, hl_diff, hc_sq, hs_sq]; ring
        _ = v₀ := by dsimp [diff]; field_simp [hr_pos.ne']; ring
    · have hl_diff : l₀ - l₁ = r := by dsimp [l₀, l₁]; ring
      rw [hl_diff, mul_assoc, hcs_prod, mul_div_cancel₀ _ hr_pos.ne']

private lemma inner_ortho_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₀ e₁ : E} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (he₀₁ : ⟪e₀, e₁⟫_ℝ = 0)
    (a₀ a₁ b₀ b₁ : ℝ) :
    ⟪a₀ • e₀ + a₁ • e₁, b₀ • e₀ + b₁ • e₁⟫_ℝ = a₀ * b₀ + a₁ * b₁ := by
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he₀₁]
  have he₀_sq : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  have he₁_sq : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    he₀_sq, he₁_sq, he₀₁, he₁₀]
  ring

/-- **Mean Hessian existence theorem** (first conclusion of `\label{lemma:MHT}`): for `0 < μ`,
`0 < L`, and any `μ`-strongly convex, `L`-smooth function `g : EuclideanSpace ℝ (Fin d) → ℝ`, for
all `x, y` there exists a symmetric positive definite matrix `A : Matrix (Fin d) (Fin d) ℝ` whose
eigenvalues lie in `[μ, L]` and which satisfies
`gradient g y - gradient g x = A (y - x)` (via `EuclideanSpace.equiv`). -/
theorem meanHessian_exists_matrix {d : ℕ} {μ L : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ : 0 < μ) (hL : 0 < L)
    (hconv : StrongConvexOn univ μ g) (hsmooth : TauCeti.HasLipschitzGrad L g (gradient g))
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, A.IsHermitian ∧ A.PosDef ∧
      (∀ i : Fin d, ∃ hA : A.IsHermitian, hA.eigenvalues i ∈ Set.Icc μ L) ∧
      (gradient g y - gradient g x).ofLp = A *ᵥ (y - x).ofLp := by
  let u : EuclideanSpace ℝ (Fin d) := y - x
  let v : EuclideanSpace ℝ (Fin d) := gradient g y - gradient g x
  by_cases hu : u = 0
  · have hxy : y = x := sub_eq_zero.mp hu
    subst hxy
    by_cases hsub : Subsingleton (EuclideanSpace ℝ (Fin d))
    · have hd0 : d = 0 := by
        by_contra hd
        have : NeZero d := ⟨hd⟩
        exact false_of_nontrivial_of_subsingleton (EuclideanSpace ℝ (Fin d))
      subst hd0
      obtain ⟨A, hA_herm, hA_pos, _, _⟩ :=
        exists_unitary_diagonal_matrix hμ (1 : Matrix.unitaryGroup (Fin 0) ℝ)
          (fun _ ↦ μ) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      exact ⟨A, hA_herm, hA_pos, fun i ↦ Fin.elim0 i, by simp⟩
    · have : Nontrivial (EuclideanSpace ℝ (Fin d)) := not_subsingleton_iff_nontrivial.1 hsub
      have hμL : μ ≤ L := hconv.le_of_hasLipschitzGrad hsmooth
      obtain ⟨A, hA_herm, hA_pos, hA_eig, _⟩ :=
        exists_unitary_diagonal_matrix hμ (1 : Matrix.unitaryGroup (Fin d) ℝ)
          (fun _ ↦ μ) (fun _ ↦ le_rfl) (fun _ ↦ hμL)
      exact ⟨A, hA_herm, hA_pos, hA_eig, by simp⟩
  · have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨u, 0, hu⟩⟩
    have hμL : μ ≤ L := hconv.le_of_hasLipschitzGrad hsmooth
    have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let u₀ : ℝ := ‖u‖
    let e₀ : EuclideanSpace ℝ (Fin d) := u₀⁻¹ • u
    have he₀_norm : ‖e₀‖ = 1 := by
      simp [e₀, u₀, norm_smul, inv_mul_cancel₀ hu_norm_pos.ne']
    let v₀ : ℝ := ⟪v, e₀⟫_ℝ / u₀
    let w : EuclideanSpace ℝ (Fin d) := v - ⟪v, e₀⟫_ℝ • e₀
    have hw_orth : ⟪e₀, w⟫_ℝ = 0 := by
      dsimp [w]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm, one_pow,
        mul_one, real_inner_comm]
      ring
    by_cases hw : w = 0
    · have hv_eq : v = v₀ • u := by
        have hw0 : v = ⟪v, e₀⟫_ℝ • e₀ := sub_eq_zero.mp hw
        rw [hw0]
        dsimp [v₀, e₀]
        rw [smul_smul]
        congr 1
      have hmono := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hconv
        hsmooth.hasFDerivAt y x
      have hv₀_low : μ ≤ v₀ := by
        have hin : ⟪v, u⟫_ℝ = v₀ * u₀ ^ 2 := by
          rw [hv_eq, real_inner_smul_left, real_inner_self_eq_norm_sq]
        change μ * u₀ ^ 2 ≤ ⟪v, u⟫_ℝ at hmono
        rw [hin] at hmono
        exact le_of_mul_le_mul_right hmono (sq_pos_of_pos hu_norm_pos)
      have hv₀_high : v₀ ≤ L := by
        have hlip := hsmooth.lipschitz y x
        change ‖v‖ ≤ L * u₀ at hlip
        rw [hv_eq, norm_smul, Real.norm_eq_abs] at hlip
        exact (le_abs_self v₀).trans (le_of_mul_le_mul_right hlip hu_norm_pos)
      obtain ⟨A, hA_herm, hA_pos, hA_eig, hA_eq⟩ :=
        exists_unitary_diagonal_matrix hμ (1 : Matrix.unitaryGroup (Fin d) ℝ)
          (fun _ ↦ v₀) (fun _ ↦ hv₀_low) (fun _ ↦ hv₀_high)
      refine ⟨A, hA_herm, hA_pos, hA_eig, ?_⟩
      have hA_val : A = v₀ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        rw [hA_eq]
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [hA_val, Matrix.smul_mulVec, Matrix.one_mulVec]
      change v.ofLp = v₀ • u.ofLp
      rw [hv_eq]
      rfl
    · have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let e₁ : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
      have he₁_norm : ‖e₁‖ = 1 := by
        simp [e₁, norm_smul, inv_mul_cancel₀ hw_norm_pos.ne']
      have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
        simp [e₁, real_inner_smul_right, hw_orth]
      let v₁ : ℝ := ‖w‖ / u₀
      have hv_decomp : v = (v₀ * u₀) • e₀ + (v₁ * u₀) • e₁ := by
        have hw_eq : w = ‖w‖ • e₁ := by
          dsimp [e₁]
          rw [smul_smul, mul_inv_cancel₀ hw_norm_pos.ne', one_smul]
        have hv0u0 : v₀ * u₀ = ⟪v, e₀⟫_ℝ := div_mul_cancel₀ _ hu_norm_pos.ne'
        have hv1u0 : v₁ * u₀ = ‖w‖ := div_mul_cancel₀ _ hu_norm_pos.ne'
        rw [hv0u0, hv1u0, ← hw_eq]
        dsimp [w]
        abel
      have hu_decomp : u = u₀ • e₀ := by
        dsimp [e₀]
        rw [smul_smul, mul_inv_cancel₀ hu_norm_pos.ne', one_smul]
      have hv_norm_sq : ‖v‖ ^ 2 = (v₀ ^ 2 + v₁ ^ 2) * u₀ ^ 2 := by
        rw [hv_decomp, ← real_inner_self_eq_norm_sq,
          inner_ortho_comb he₀_norm he₁_norm he₀₁ (v₀ * u₀) (v₁ * u₀) (v₀ * u₀) (v₁ * u₀)]
        ring
      have hvu_inner : ⟪v, u⟫_ℝ = v₀ * u₀ ^ 2 := by
        have hu_d : u = u₀ • e₀ + (0 : ℝ) • e₁ := by simp [hu_decomp]
        rw [hv_decomp, hu_d,
          inner_ortho_comb he₀_norm he₁_norm he₀₁ (v₀ * u₀) (v₁ * u₀) u₀ 0]
        ring
      have hnest := TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad
        hμ hL hconv hsmooth y x
      change μ * L / (μ + L) * u₀ ^ 2 + 1 / (μ + L) * ‖v‖ ^ 2 ≤ ⟪v, u⟫_ℝ at hnest
      rw [hv_norm_sq, hvu_inner] at hnest
      have hsum_pos : 0 < μ + L := add_pos hμ hL
      have hnes_quad : (v₀ - μ) * (L - v₀) ≥ v₁ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hnest hsum_pos.le
        have h1 : (μ + L) * (μ * L / (μ + L) * u₀ ^ 2 +
            1 / (μ + L) * ((v₀ ^ 2 + v₁ ^ 2) * u₀ ^ 2)) =
            (μ * L + v₀ ^ 2 + v₁ ^ 2) * u₀ ^ 2 := by
          field_simp [hsum_pos.ne']
          ring
        rw [h1] at hmul
        have hdiv := le_of_mul_le_mul_right (by linarith :
          (μ * L + v₀ ^ 2 + v₁ ^ 2) * u₀ ^ 2 ≤ ((μ + L) * v₀) * u₀ ^ 2) (sq_pos_of_pos hu_norm_pos)
        linarith
      obtain ⟨l₀, l₁, c, s, hl₀, hl₁, hcs1, hcs_v0, hcs_v1⟩ :=
        exists_two_by_two_eigenvalues hμL hnes_quad
      let q₀ : EuclideanSpace ℝ (Fin d) := c • e₀ + s • e₁
      let q₁ : EuclideanSpace ℝ (Fin d) := (-s) • e₀ + c • e₁
      have hq₀_norm : ‖q₀‖ = 1 := by
        have hsq : ‖q₀‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]
          dsimp only [q₀]
          rw [inner_ortho_comb he₀_norm he₁_norm he₀₁ c s c s]
          linarith
        rw [sq_eq_one_iff] at hsq
        exact hsq.resolve_right (by linarith [norm_nonneg q₀])
      have hq₁_norm : ‖q₁‖ = 1 := by
        have hsq : ‖q₁‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]
          dsimp only [q₁]
          rw [inner_ortho_comb he₀_norm he₁_norm he₀₁ (-s) c (-s) c]
          linarith
        rw [sq_eq_one_iff] at hsq
        exact hsq.resolve_right (by linarith [norm_nonneg q₁])
      have hq₀₁ : ⟪q₀, q₁⟫_ℝ = 0 := by
        dsimp only [q₀, q₁]
        rw [inner_ortho_comb he₀_norm he₁_norm he₀₁ c s (-s) c]
        ring
      have hq_ne : q₀ ≠ q₁ := by
        intro heq
        have h1 : ⟪q₀, q₁⟫_ℝ = 1 := by rw [← heq, real_inner_self_eq_norm_sq, hq₀_norm, one_pow]
        linarith
      have hd_ge_two : 2 ≤ d := by
        by_contra hlt
        push Not at hlt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hd0 | hd1
        · have hd0' : d = 0 := by omega
          subst hd0'
          exact hu (Subsingleton.elim u 0)
        · subst hd1
          have he₀_zero : e₀.ofLp 0 ≠ 0 := by
            intro h0
            have hu0 : u = 0 := by
              ext i
              fin_cases i
              have : u₀⁻¹ * u.ofLp 0 = 0 := h0
              exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hu_norm_pos.ne')
            exact hu hu0
          have hv_col : v = (v.ofLp 0 / e₀.ofLp 0) • e₀ := by
            ext i
            fin_cases i
            simp [div_mul_cancel₀ _ he₀_zero]
          have hw0 : w = 0 := by
            dsimp only [w]
            rw [hv_col, real_inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm, one_pow,
              mul_one, sub_self]
          exact hw hw0
      let i₀ : Fin d := ⟨0, by omega⟩
      let i₁ : Fin d := ⟨1, by omega⟩
      have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
      let idxSet : Set (Fin d) := {i₀, i₁}
      let v₀₁ : Fin d → EuclideanSpace ℝ (Fin d) := fun k ↦ if k = i₀ then q₀ else q₁
      have horthS : Orthonormal ℝ (idxSet.domRestrict v₀₁) := by
        rw [orthonormal_iff_ite]
        intro ⟨a, ha⟩ ⟨b, hb⟩
        simp only [idxSet, mem_insert_iff, mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · simp [v₀₁, hq₀_norm]
        · simp [v₀₁, hi₀₁, hi₀₁.symm, hq₀₁]
        · simp only [Subtype.mk.injEq, hi₀₁.symm, ↓reduceIte, Set.domRestrict_apply, v₀₁]
          rw [real_inner_comm]
          exact hq₀₁
        · simp [v₀₁, hi₀₁.symm, hq₁_norm]
      have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by simp
      obtain ⟨b, hb_ext⟩ := horthS.exists_orthonormalBasis_extension_of_card_eq hcard
      let j₀ : Fin d := i₀
      let j₁ : Fin d := i₁
      have hj₀ : b j₀ = q₀ := by
        simpa [j₀, v₀₁] using hb_ext i₀ (mem_insert i₀ {i₁})
      have hj₁ : b j₁ = q₁ := by
        simpa [j₁, v₀₁, hi₀₁.symm] using hb_ext i₁ (mem_insert_of_mem i₀ (mem_singleton i₁))
      have hj₀₁ : j₀ ≠ j₁ := hi₀₁
      let D : Fin d → ℝ := fun k ↦ if k = j₀ then l₀ else if k = j₁ then l₁ else μ
      have hD_low : ∀ k, μ ≤ D k := fun k ↦ by
        dsimp [D]
        split_ifs
        · exact hl₀.1
        · exact hl₁.1
        · exact le_rfl
      have hD_high : ∀ k, D k ≤ L := fun k ↦ by
        dsimp [D]
        split_ifs
        · exact hl₀.2
        · exact hl₁.2
        · exact hμL
      let U : Matrix.unitaryGroup (Fin d) ℝ :=
        ⟨(EuclideanSpace.basisFun (Fin d) ℝ).toBasis.toMatrix b.toBasis,
          (EuclideanSpace.basisFun (Fin d) ℝ).toMatrix_orthonormalBasis_mem_unitary b⟩
      obtain ⟨A, hA_herm, hA_pos, hA_eig, hA_eq⟩ :=
        exists_unitary_diagonal_matrix hμ U D hD_low hD_high
      refine ⟨A, hA_herm, hA_pos, hA_eig, ?_⟩
      -- Verify `A *ᵥ u.ofLp = v.ofLp` via the orthonormal basis `b`
      have hU_col : ∀ k : Fin d, (U : Matrix (Fin d) (Fin d) ℝ) *ᵥ Pi.single k 1 = (b k).ofLp := by
        intro k
        rw [Matrix.mulVec_single_one]
        rfl
      have hstarU_vec : ∀ k : Fin d,
          star (U : Matrix (Fin d) (Fin d) ℝ) *ᵥ (b k).ofLp = Pi.single k 1 := by
        intro k
        rw [← hU_col k, Matrix.mulVec_mulVec, Unitary.coe_star_mul_self, Matrix.one_mulVec]
      have hA_on_b : ∀ k : Fin d, A *ᵥ (b k).ofLp = (D k) • (b k).ofLp := by
        intro k
        have hsing : Pi.single k (D k) = D k • Pi.single k (1 : ℝ) := by
          ext i
          by_cases hik : i = k <;> simp [hik]
        rw [hA_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hstarU_vec k,
          Matrix.diagonal_mulVec_single, mul_one, hsing, Matrix.mulVec_smul, hU_col k]
      have he₀_lin : e₀ = c • q₀ - s • q₁ := by
        have h1 : c • (c • e₀ + s • e₁) - s • ((-s) • e₀ + c • e₁) =
            (c ^ 2 + s ^ 2) • e₀ := by
          module
        dsimp only [q₀, q₁]
        rw [h1, hcs1, one_smul]
      have he₁_lin : e₁ = s • q₀ + c • q₁ := by
        have h1 : s • (c • e₀ + s • e₁) + c • ((-s) • e₀ + c • e₁) =
            (c ^ 2 + s ^ 2) • e₁ := by
          module
        dsimp only [q₀, q₁]
        rw [h1, hcs1, one_smul]
      have hu_b : u.ofLp = (u₀ * c) • (b j₀).ofLp + (-u₀ * s) • (b j₁).ofLp := by
        rw [hj₀, hj₁]
        have huq : u = (u₀ * c) • q₀ + (-u₀ * s) • q₁ := by
          rw [hu_decomp, he₀_lin]
          module
        simpa only [WithLp.ofLp_add, WithLp.ofLp_smul] using congrArg WithLp.ofLp huq
      have hA_u : A *ᵥ u.ofLp =
          (u₀ * c * D j₀) • (b j₀).ofLp + (-u₀ * s * D j₁) • (b j₁).ofLp := by
        rw [hu_b, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          hA_on_b j₀, hA_on_b j₁, smul_smul, smul_smul]
      have hDj₀ : D j₀ = l₀ := by simp [D]
      have hDj₁ : D j₁ = l₁ := by simp [D, hj₀₁.symm]
      rw [hDj₀, hDj₁, hj₀, hj₁] at hA_u
      have hv_q : v = (u₀ * c * l₀) • q₀ + (-u₀ * s * l₁) • q₁ := by
        rw [hv_decomp, he₀_lin, he₁_lin]
        have hq_alg : (v₀ * u₀) • (c • q₀ - s • q₁) + (v₁ * u₀) • (s • q₀ + c • q₁) =
            ((v₀ * c + v₁ * s) * u₀) • q₀ + ((-v₀ * s + v₁ * c) * u₀) • q₁ := by
          module
        rw [hq_alg]
        have hcoef₀ : v₀ * c + v₁ * s = c * l₀ := by
          calc
            v₀ * c + v₁ * s = (l₀ * c ^ 2 + l₁ * s ^ 2) * c + ((l₀ - l₁) * c * s) * s := by
              rw [hcs_v0, hcs_v1]
            _ = c * l₀ * (c ^ 2 + s ^ 2) := by ring
            _ = c * l₀ := by rw [hcs1, mul_one]
        have hcoef₁ : -v₀ * s + v₁ * c = -s * l₁ := by
          calc
            -v₀ * s + v₁ * c = -(l₀ * c ^ 2 + l₁ * s ^ 2) * s + ((l₀ - l₁) * c * s) * c := by
              rw [hcs_v0, hcs_v1]
            _ = -s * l₁ * (c ^ 2 + s ^ 2) := by ring
            _ = -s * l₁ := by rw [hcs1, mul_one]
        rw [hcoef₀, hcoef₁]
        module
      rw [hA_u]
      change v.ofLp = _
      simpa only [WithLp.ofLp_add, WithLp.ofLp_smul] using congrArg WithLp.ofLp hv_q

end MeanHessianAndContraction

section AffineRecurrence

/-- **Convergence of perturbed geometric recurrences**: if
`0 ≤ α < 1`, `b t → b*` as `t → ∞`, and `x (t + 1) = α * x t + b t`, then
`x t → b* / (1 - α)` as `t → ∞`. -/
theorem tendsto_affineRecurrence {α bStar : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {b x : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 bStar))
    (hx : ∀ t : ℕ, x (t + 1) = α * x t + b t) :
    Tendsto x atTop (𝓝 (bStar / (1 - α))) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let e : ℕ → ℝ := fun k ↦ b k - bStar
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using hb.sub (tendsto_const_nhds (x := bStar))
  have hunroll : ∀ t : ℕ, x t - bStar / (1 - α) =
      α ^ t * (x 0 - bStar / (1 - α)) + ∑ k ∈ Finset.range t, α ^ (t - 1 - k) * e k := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hx t, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      have hsum_shift : ∑ k ∈ Finset.range t, α ^ (t - k) * e k =
          α * ∑ k ∈ Finset.range t, α ^ (t - 1 - k) * e k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkt : k < t := Finset.mem_range.mp hk
        have hexp : t - k = (t - 1 - k) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      rw [hsum_shift]
      have hstep : α * x t + b t - bStar / (1 - α) =
          α * (x t - bStar / (1 - α)) + e t := by
        dsimp [e]
        field_simp [h1α.ne']
        ring
      rw [hstep, ih]
      ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hA_lim : Tendsto (fun t : ℕ ↦ α ^ t * (x 0 - bStar / (1 - α))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const (x 0 - bStar / (1 - α))
  obtain ⟨τ₁, hτ₁⟩ := Metric.tendsto_atTop.mp hA_lim (ε / 2) (by positivity)
  let δ : ℝ := (1 - α) * ε / 4
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp he δ (by positivity)
  have he_bdd : ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, |e k| ≤ M := by
    let M₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      (fun k ↦ |e k|)
    refine ⟨max M₀ δ + 1, by positivity, fun k ↦ ?_⟩
    by_cases hk : k ≤ N
    · have hle : |e k| ≤ M₀ :=
        Finset.le_sup' (fun j ↦ |e j|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      linarith [le_max_left M₀ δ]
    · push Not at hk
      have hle : |e k| ≤ δ := by
        simpa [Real.dist_eq] using (hN k hk.le).le
      linarith [le_max_right M₀ δ]
  obtain ⟨M, hM_pos, hM⟩ := he_bdd
  have hH_lim : Tendsto (fun t : ℕ ↦ M / (1 - α) * α ^ (t - N)) atTop (𝓝 0) := by
    have hsub_top : Tendsto (fun t : ℕ ↦ t - N) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨m + N, fun n hn ↦ by omega⟩
    have hpow : Tendsto (fun t : ℕ ↦ α ^ (t - N)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).comp hsub_top
    simpa using hpow.const_mul (M / (1 - α))
  obtain ⟨τ₂, hτ₂⟩ := Metric.tendsto_atTop.mp hH_lim (ε / 4) (by positivity)
  refine ⟨max τ₁ (max τ₂ N), fun t ht ↦ ?_⟩
  have ht₁ : τ₁ ≤ t := (le_max_left _ _).trans ht
  have ht₂ : τ₂ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have htN : N ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  rw [Real.dist_eq, hunroll t]
  have hA_bound : |α ^ t * (x 0 - bStar / (1 - α))| < ε / 2 := by
    simpa [Real.dist_eq] using hτ₁ t ht₁
  have hsplit : ∑ k ∈ Finset.range t, α ^ (t - 1 - k) * e k =
      (∑ k ∈ Finset.range N, α ^ (t - 1 - k) * e k) +
        (∑ k ∈ Finset.Ico N t, α ^ (t - 1 - k) * e k) := by
    rw [← Finset.sum_range_add_sum_Ico _ htN]
  have hT_bound : |∑ k ∈ Finset.Ico N t, α ^ (t - 1 - k) * e k| ≤ ε / 4 := by
    calc
      |∑ k ∈ Finset.Ico N t, α ^ (t - 1 - k) * e k|
        ≤ ∑ k ∈ Finset.Ico N t, |α ^ (t - 1 - k) * e k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.Ico N t, α ^ (t - 1 - k) * |e k| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hα0 _)]
      _ ≤ ∑ k ∈ Finset.Ico N t, α ^ (t - 1 - k) * δ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkN : N ≤ k := (Finset.mem_Ico.mp hk).1
          exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hN k hkN).le)
            (pow_nonneg hα0 _)
      _ = (∑ k ∈ Finset.Ico N t, α ^ (t - 1 - k)) * δ := by rw [← Finset.sum_mul]
      _ ≤ (1 / (1 - α)) * δ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsum_eq : ∑ k ∈ Finset.Ico N t, α ^ (t - 1 - k) =
              ∑ j ∈ Finset.range (t - N), α ^ j := by
            refine Finset.sum_bij (fun k _ ↦ t - 1 - k) ?_ ?_ ?_ ?_
            · intro k hk
              rw [Finset.mem_Ico] at hk
              rw [Finset.mem_range]; omega
            · intro k₁ hk₁ k₂ hk₂ heq
              rw [Finset.mem_Ico] at hk₁ hk₂; omega
            · intro j hj
              rw [Finset.mem_range] at hj
              refine ⟨t - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k _; rfl
          have hgeom_eq : (α ^ (t - N) - 1) / (α - 1) = (1 - α ^ (t - N)) / (1 - α) := by
            field_simp [h1α.ne', sub_ne_zero.mpr hα1.ne]
            ring
          rw [hsum_eq, geom_sum_eq hα1.ne, hgeom_eq]
          exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hα0 _)) h1α.le
      _ = ε / 4 := by dsimp [δ]; field_simp [h1α.ne']
  have hH_bound : |∑ k ∈ Finset.range N, α ^ (t - 1 - k) * e k| ≤ ε / 4 := by
    calc
      |∑ k ∈ Finset.range N, α ^ (t - 1 - k) * e k|
        ≤ ∑ k ∈ Finset.range N, |α ^ (t - 1 - k) * e k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range N, α ^ (t - 1 - k) * |e k| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hα0 _)]
      _ ≤ ∑ k ∈ Finset.range N, α ^ (t - 1 - k) * M := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hM k) (pow_nonneg hα0 _)
      _ = M * ∑ k ∈ Finset.range N, α ^ (t - 1 - k) := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ M * (α ^ (t - N) / (1 - α)) := by
          refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
          have hbij : ∑ j ∈ Finset.range N, α ^ (N - 1 - j) = ∑ j ∈ Finset.range N, α ^ j := by
            refine Finset.sum_bij (fun j _ ↦ N - 1 - j) ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
            · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
            · intro j hj; rw [Finset.mem_range] at hj
              exact ⟨N - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
            · intro j _; rfl
          have hsum_eq' : ∑ k ∈ Finset.range N, α ^ (t - 1 - k) =
              α ^ (t - N) * ∑ j ∈ Finset.range N, α ^ j := by
            have h1 : ∑ k ∈ Finset.range N, α ^ (t - 1 - k) =
                α ^ (t - N) * ∑ k ∈ Finset.range N, α ^ (N - 1 - k) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkN : k < N := Finset.mem_range.mp hk
              have hexp : t - 1 - k = (t - N) + (N - 1 - k) := by omega
              rw [hexp, pow_add]
            rw [h1, hbij]
          have hgeom_eq' : (α ^ N - 1) / (α - 1) = (1 - α ^ N) / (1 - α) := by
            field_simp [h1α.ne', sub_ne_zero.mpr hα1.ne]
            ring
          rw [hsum_eq', geom_sum_eq hα1.ne, hgeom_eq']
          have hle1 : (1 - α ^ N) / (1 - α) ≤ 1 / (1 - α) :=
            div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hα0 _)) h1α.le
          rw [one_div] at hle1
          exact mul_le_mul_of_nonneg_left hle1 (pow_nonneg hα0 _)
      _ = M / (1 - α) * α ^ (t - N) := by ring
      _ ≤ ε / 4 := by
          have hlt := hτ₂ t ht₂
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
          exact hlt.le
  rw [hsplit]
  have habs := abs_add_le (α ^ t * (x 0 - bStar / (1 - α)))
    ((∑ k ∈ Finset.range N, α ^ (t - 1 - k) * e k) +
      (∑ k ∈ Finset.Ico N t, α ^ (t - 1 - k) * e k))
  have habs2 := abs_add_le (∑ k ∈ Finset.range N, α ^ (t - 1 - k) * e k)
    (∑ k ∈ Finset.Ico N t, α ^ (t - 1 - k) * e k)
  linarith

end AffineRecurrence

end Papers.arxiv_2510_13052

end
