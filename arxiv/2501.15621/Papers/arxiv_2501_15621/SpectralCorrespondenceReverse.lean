module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shikun Cui and Dmitry E. Pelinovsky, "Instability bands for periodic traveling waves in the
modified Korteweg-de Vries equation", arXiv:2501.15621 (v1), https://arxiv.org/abs/2501.15621.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2501_15621.TravelingWaves
public import Papers.arxiv_2501_15621.LaxPairSquaredEigenfunctions
public import Papers.arxiv_2501_15621.SpectralCorrespondence
public import Papers.arxiv_2501_15621.SpectralCorrespondenceWronskian

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Reverse Spectral Inclusion and Bidirectional Equivalence for Unstable mKdV Eigenvalues

This module proves the reverse spectral inclusion and full unstable spectral equivalence of
Section 3 of Cui and Pelinovsky (`arXiv:2501.15621v1`): for a smooth, even, `L`-periodic
traveling-wave profile `U` of the focusing mKdV equation, every unstable stability eigenvalue
`Λ ∈ stabilitySpectrum c U` with `Λ.re ≠ 0` arises from the AKNS Lax spectrum via
`Λ^2 = 4 P(λ)` for some `λ ∈ laxSpectrum U`. Combining this with the forward inclusion yields
bidirectional criteria for spectral stability and instability. All proofs use standard Lean
axioms.

## Source correspondence

* `MKDVstabilityPerWave.tex` (`arXiv:2501.15621v1`):
  - Section 3:
    `exists_mem_laxSpectrum_sq_eq_four_mul_charPolyP_of_mem_stabilitySpectrum`,
    `mem_stabilitySpectrumOf_of_mem_stabilitySpectrum_of_not_mem_imaginaryAxis`,
    `stabilitySpectrum_subset_imaginaryAxis_iff`,
    `exists_not_mem_imaginaryAxis_stabilitySpectrum_iff`,
    `stabilitySpectrum_eq_stabilitySpectrumOf_of_imaginaryAxis_subset`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_15621

open Matrix

/-! ### 1. Local Calculus and Generalized-Jet Helpers -/

private lemma fin3_ext {α : Type*} {v w : Fin 3 → α}
    (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w :=
  funext fun i ↦ match i with | 0 => h0 | 1 => h1 | 2 => h2

private lemma rev_contDiff_two_hasDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    (∀ x : ℝ, HasDerivAt f (deriv f x) x) ∧
      (∀ x : ℝ, HasDerivAt (deriv f) (iteratedDeriv 2 f x) x) := by
  have h1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (by norm_num; exact hf)).2.2
  have h2 : Differentiable ℝ (deriv f) := hd1.differentiable (by norm_num)
  exact ⟨fun x ↦ (h1 x).hasDerivAt, fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (h2 x).hasDerivAt⟩

private lemma rev_isBoundedScalar_of_periodic_norm {L : ℝ} {f : ℝ → ℂ}
    (hL : 0 < L) (hcont : Continuous f) (hper : Function.Periodic (fun x ↦ ‖f x‖) L) :
    IsBoundedScalar f := by
  rcases isCompact_Icc.bddAbove_image (continuous_norm.comp hcont).continuousOn with ⟨C, hC⟩
  rw [isBoundedScalar_iff]
  refine ⟨C, fun x ↦ ?_⟩
  let y : ℝ := x - ⌊x / L⌋ * L
  have hy_eq : ‖f y‖ = ‖f x‖ := hper.sub_int_mul_eq ⌊x / L⌋
  have hy_mem : y ∈ Set.Icc 0 L := by
    have hfr : y = Int.fract (x / L) * L := by
      dsimp [y]; rw [Int.fract, sub_mul, div_mul_cancel₀ x hL.ne']
    rw [hfr]
    exact ⟨mul_nonneg (Int.fract_nonneg _) hL.le,
      mul_le_of_le_one_left hL.le (le_of_lt (Int.fract_lt_one _))⟩
  rw [← hy_eq]; exact hC ⟨y, hy_mem, rfl⟩

private lemma rev_periodic_deriv_of_periodic {L : ℝ} {U : ℝ → ℝ} (hper : Function.Periodic U L) :
    Function.Periodic (deriv U) L := fun x ↦ by
  have hfun : (fun y ↦ U (y + L)) = U := funext hper
  simpa [hfun] using (deriv_comp_add_const U L x).symm

private lemma rev_hasDerivAt_matMulVec {B : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {B' : Matrix (Fin 2) (Fin 2) ℂ} {v : ℝ → Fin 2 → ℂ} {v' : Fin 2 → ℂ} {x : ℝ}
    (hB : ∀ i j : Fin 2, HasDerivAt (fun y ↦ B y i j) (B' i j) x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun y ↦ B y *ᵥ v y) (B' *ᵥ v x + B x *ᵥ v') x := by
  have hv0 := hasDerivAt_pi.mp hv 0; have hv1 := hasDerivAt_pi.mp hv 1
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  have heq : (fun y ↦ (B y *ᵥ v y) i) = fun y ↦ B y i 0 * v y 0 + B y i 1 * v y 1 := by
    ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [heq]
  convert ((hB i 0).mul hv0).fun_add ((hB i 1).mul hv1) using 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma rev_hasDerivAt_travelingLaxA_entry {c b : ℝ} {U : ℝ → ℝ}
    (hprof : IsTravelingProfile2 c b U) (lam : ℂ) (x : ℝ) (i j : Fin 2) :
    HasDerivAt
      (fun y : ℝ ↦ travelingLaxA (c : ℂ) (U y : ℂ) ((deriv U y : ℝ) : ℂ)
        ((iteratedDeriv 2 U y : ℝ) : ℂ) lam i j)
      ((laxL (U x : ℂ) lam *
          travelingLaxA (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ)
            ((iteratedDeriv 2 U x : ℝ) : ℂ) lam -
        travelingLaxA (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ)
            ((iteratedDeriv 2 U x : ℝ) : ℂ) lam *
          laxL (U x : ℂ) lam) i j) x := by
  rw [isTravelingProfile2_iff] at hprof
  obtain ⟨hU1, hU2⟩ := rev_contDiff_two_hasDerivAt hprof.1
  have hu : HasDerivAt (fun y : ℝ ↦ (U y : ℂ)) ((deriv U x : ℝ) : ℂ) x := (hU1 x).ofReal_comp
  have hu' : HasDerivAt (fun y : ℝ ↦ ((deriv U y : ℝ) : ℂ))
      ((iteratedDeriv 2 U x : ℝ) : ℂ) x := (hU2 x).ofReal_comp
  have hUeq : ∀ y : ℝ,
      2 * (U y : ℂ) ^ 3 + ((iteratedDeriv 2 U y : ℝ) : ℂ) - (c : ℂ) * (U y : ℂ) = (b : ℂ) := by
    intro y
    have hyc : ((iteratedDeriv 2 U y : ℝ) : ℂ) + 2 * (U y : ℂ) ^ 3 - (c : ℂ) * (U y : ℂ) =
        (b : ℂ) := by exact_mod_cast hprof.2 y
    linear_combination hyc
  have hu2 : HasDerivAt (fun y : ℝ ↦ (U y : ℂ) ^ 2)
      (2 * (U x : ℂ) * ((deriv U x : ℝ) : ℂ)) x := by
    convert hu.pow 2 using 1; simp [mul_comm]
  match i, j with
  | 0, 0 =>
    have hfun : (fun y ↦ travelingLaxA (c : ℂ) (U y : ℂ) ((deriv U y : ℝ) : ℂ)
        ((iteratedDeriv 2 U y : ℝ) : ℂ) lam 0 0) =
        fun y ↦ -4 * lam ^ 3 - 2 * lam * (U y : ℂ) ^ 2 + (c : ℂ) * lam := by ext y; simp
    rw [hfun]
    convert ((hasDerivAt_const x (-4 * lam ^ 3)).fun_sub (hu2.const_mul (2 * lam))).fun_add
      (hasDerivAt_const x ((c : ℂ) * lam)) using 1
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  | 0, 1 =>
    have hfun : (fun y ↦ travelingLaxA (c : ℂ) (U y : ℂ) ((deriv U y : ℝ) : ℂ)
        ((iteratedDeriv 2 U y : ℝ) : ℂ) lam 0 1) =
        fun y ↦ -(4 * lam ^ 2 * (U y : ℂ) + (b : ℂ) + 2 * lam * ((deriv U y : ℝ) : ℂ)) := by
      ext y; simp only [travelingLaxA_apply_zero_one]; linear_combination -(hUeq y)
    rw [hfun]
    convert (((hu.const_mul (4 * lam ^ 2)).fun_add (hasDerivAt_const x (b : ℂ))).fun_add
      (hu'.const_mul (2 * lam))).neg using 1
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  | 1, 0 =>
    have hfun : (fun y ↦ travelingLaxA (c : ℂ) (U y : ℂ) ((deriv U y : ℝ) : ℂ)
        ((iteratedDeriv 2 U y : ℝ) : ℂ) lam 1 0) =
        fun y ↦ 4 * lam ^ 2 * (U y : ℂ) + (b : ℂ) - 2 * lam * ((deriv U y : ℝ) : ℂ) := by
      ext y; simp only [travelingLaxA_apply_one_zero]; linear_combination hUeq y
    rw [hfun]
    convert ((hu.const_mul (4 * lam ^ 2)).fun_add (hasDerivAt_const x (b : ℂ))).fun_sub
      (hu'.const_mul (2 * lam)) using 1
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  | 1, 1 =>
    have hfun : (fun y ↦ travelingLaxA (c : ℂ) (U y : ℂ) ((deriv U y : ℝ) : ℂ)
        ((iteratedDeriv 2 U y : ℝ) : ℂ) lam 1 1) =
        fun y ↦ 4 * lam ^ 3 + 2 * lam * (U y : ℂ) ^ 2 - (c : ℂ) * lam := by ext y; simp
    rw [hfun]
    convert ((hasDerivAt_const x (4 * lam ^ 3)).fun_add (hu2.const_mul (2 * lam))).fun_sub
      (hasDerivAt_const x ((c : ℂ) * lam)) using 1
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

private lemma even_profile_at0_equations {c b d : ℝ} {U : ℝ → ℝ}
    (heven : ∀ x : ℝ, U (-x) = U x) (hprof : IsTravelingProfile2 c b U)
    (hinv : IsFirstOrderInvariant c b d U) :
    deriv U 0 = 0 ∧
      ((iteratedDeriv 2 U 0 : ℝ) : ℂ) + 2 * (U 0 : ℂ) ^ 3 - (c : ℂ) * (U 0 : ℂ) = (b : ℂ) ∧
      (U 0 : ℂ) ^ 4 - (c : ℂ) * (U 0 : ℂ) ^ 2 - 2 * (b : ℂ) * (U 0 : ℂ) = (d : ℂ) := by
  have hprof' := (isTravelingProfile2_iff c b U).mp hprof
  have hinv' := (isFirstOrderInvariant_iff c b d U).mp hinv
  have hU'0 : deriv U 0 = 0 := deriv_even_zero heven
  have h40 : ((iteratedDeriv 2 U 0 : ℝ) : ℂ) + 2 * (U 0 : ℂ) ^ 3 - (c : ℂ) * (U 0 : ℂ) =
      (b : ℂ) := by exact_mod_cast hprof'.2 0
  have h50 : (U 0 : ℂ) ^ 4 - (c : ℂ) * (U 0 : ℂ) ^ 2 - 2 * (b : ℂ) * (U 0 : ℂ) = (d : ℂ) := by
    have h1 := hinv'.2 0; rw [quarticQ_apply, hU'0] at h1
    exact_mod_cast (by linarith : U 0 ^ 4 - c * U 0 ^ 2 - 2 * b * U 0 = d)
  exact ⟨hU'0, h40, h50⟩

private lemma initVec_vec_ne_zero {c b d u₀ Ω lam : ℂ} {useA : Bool}
    (hΩ : Ω ≠ 0) (hs0 : scaleS0 useA c u₀ Ω lam ≠ 0)
    (h5 : u₀ ^ 4 - c * u₀ ^ 2 - 2 * b * u₀ = d)
    (hP : charPolyP c d b lam = Ω ^ 2)
    {p q : ℝ → ℂ} (hp0 : p 0 = initVec useA c b u₀ Ω lam 0)
    (hq0 : q 0 = initVec useA c b u₀ Ω lam 1) :
    (![p 0, q 0] : Fin 2 → ℂ) ≠ 0 := by
  intro h0
  have hp0z : initVec useA c b u₀ Ω lam 0 = 0 := by
    rw [← hp0]; exact congr_fun h0 0
  have hq0z : initVec useA c b u₀ Ω lam 1 = 0 := by
    rw [← hq0]; exact congr_fun h0 1
  have hsq : initVec useA c b u₀ Ω lam 0 ^ 2 - initVec useA c b u₀ Ω lam 1 ^ 2 =
      scaleS0 useA c u₀ Ω lam * Ω := by
    rw [charPolyP_apply] at hP
    cases useA
    · simp only [initVec_false_zero, initVec_false_one, scaleS0_false]
      linear_combination 4 * lam ^ 2 * h5 + hP
    · simp only [initVec_true_zero, initVec_true_one, scaleS0_true]
      linear_combination -4 * lam ^ 2 * h5 - hP
  rw [hp0z, hq0z] at hsq
  exact mul_ne_zero hs0 hΩ (by linear_combination -hsq)

private lemma hasDerivAt_laxVec {U : ℝ → ℝ} {lam : ℂ} {p q : ℝ → ℂ}
    (hpq : IsLaxODESolution U lam p q) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (![p y, q y] : Fin 2 → ℂ))
      (laxL (U x : ℂ) lam *ᵥ ![p x, q x]) x := by
  have hpq' := (isLaxODESolution_iff ..).mp hpq
  exact hasDerivAt_pi.mpr fun i ↦ by
    fin_cases i
    · simpa [laxL_mulVec] using (hpq' x).1
    · simpa [laxL_mulVec] using (hpq' x).2

private lemma hasDerivAt_components_of_lax_inhom {U : ℝ → ℝ} {lam : ℂ}
    {Ψ f : ℝ → Fin 2 → ℂ}
    (hΨ : ∀ x : ℝ, HasDerivAt Ψ (laxL (U x : ℂ) lam *ᵥ Ψ x + f x) x) (x : ℝ) :
    HasDerivAt (fun y ↦ Ψ y 0) (lam * Ψ x 0 + (U x : ℂ) * Ψ x 1 + f x 0) x ∧
      HasDerivAt (fun y ↦ Ψ y 1) (-(U x : ℂ) * Ψ x 0 - lam * Ψ x 1 + f x 1) x := by
  have h0 := hasDerivAt_pi.mp (hΨ x) 0
  have h1 := hasDerivAt_pi.mp (hΨ x) 1
  refine ⟨?_, ?_⟩
  · convert h0 using 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · convert h1 using 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma hasDerivAt_lax_jet3_zero {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) {lam : ℂ}
    {p q : ℝ → ℂ} (hpq : IsLaxODESolution U lam p q) :
    let p1 := fun x ↦ lam * p x + (U x : ℂ) * q x + 0
    let q1 := fun x ↦ -(U x : ℂ) * p x - lam * q x + 0
    let p2 := fun x ↦ lam * p1 x + ((deriv U x : ℝ) : ℂ) * q x + (U x : ℂ) * q1 x + 0
    let q2 := fun x ↦ -((deriv U x : ℝ) : ℂ) * p x - (U x : ℂ) * p1 x - lam * q1 x + 0
    let p3 := fun x ↦ lam * p2 x + ((iteratedDeriv 2 U x : ℝ) : ℂ) * q x +
      2 * ((deriv U x : ℝ) : ℂ) * q1 x + (U x : ℂ) * q2 x + 0
    let q3 := fun x ↦ -((iteratedDeriv 2 U x : ℝ) : ℂ) * p x -
      2 * ((deriv U x : ℝ) : ℂ) * p1 x - (U x : ℂ) * p2 x - lam * q2 x + 0
    (∀ x, HasDerivAt p1 (p2 x) x) ∧ (∀ x, HasDerivAt q1 (q2 x) x) ∧
      (∀ x, HasDerivAt p2 (p3 x) x) ∧ (∀ x, HasDerivAt q2 (q3 x) x) := by
  have hpq' := (isLaxODESolution_iff ..).mp hpq
  exact hasDerivAt_lax_inhom_jet3 hU
    (f := fun _ ↦ (0 : ℂ)) (f1 := fun _ ↦ 0) (f2 := fun _ ↦ 0)
    (g := fun _ ↦ (0 : ℂ)) (g1 := fun _ ↦ 0) (g2 := fun _ ↦ 0)
    (fun x ↦ by simpa using (hpq' x).1) (fun x ↦ by simpa using (hpq' x).2)
    (fun x ↦ hasDerivAt_const x 0) (fun x ↦ hasDerivAt_const x 0)
    (fun x ↦ hasDerivAt_const x 0) (fun x ↦ hasDerivAt_const x 0)

private lemma hasDerivAt_lax_jet3_one {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) {lam : ℂ}
    {p q p₁ q₁ : ℝ → ℂ} (hpq : IsLaxODESolution U lam p q)
    (hpq₁ : ∀ x : ℝ, HasDerivAt p₁ (lam * p₁ x + (U x : ℂ) * q₁ x + p x) x ∧
      HasDerivAt q₁ (-(U x : ℂ) * p₁ x - lam * q₁ x - q x) x) :
    let p1 := fun x ↦ lam * p₁ x + (U x : ℂ) * q₁ x + p x
    let q1 := fun x ↦ -(U x : ℂ) * p₁ x - lam * q₁ x + -q x
    let p2 := fun x ↦ lam * p1 x + ((deriv U x : ℝ) : ℂ) * q₁ x + (U x : ℂ) * q1 x +
      (lam * p x + (U x : ℂ) * q x + 0)
    let q2 := fun x ↦ -((deriv U x : ℝ) : ℂ) * p₁ x - (U x : ℂ) * p1 x - lam * q1 x +
      -(-(U x : ℂ) * p x - lam * q x + 0)
    let p3 := fun x ↦ lam * p2 x + ((iteratedDeriv 2 U x : ℝ) : ℂ) * q₁ x +
      2 * ((deriv U x : ℝ) : ℂ) * q1 x + (U x : ℂ) * q2 x +
      (lam * (lam * p x + (U x : ℂ) * q x + 0) + ((deriv U x : ℝ) : ℂ) * q x +
        (U x : ℂ) * (-(U x : ℂ) * p x - lam * q x + 0) + 0)
    let q3 := fun x ↦ -((iteratedDeriv 2 U x : ℝ) : ℂ) * p₁ x -
      2 * ((deriv U x : ℝ) : ℂ) * p1 x - (U x : ℂ) * p2 x - lam * q2 x +
      -(-((deriv U x : ℝ) : ℂ) * p x - (U x : ℂ) * (lam * p x + (U x : ℂ) * q x + 0) -
        lam * (-(U x : ℂ) * p x - lam * q x + 0) + 0)
    (∀ x, HasDerivAt p1 (p2 x) x) ∧ (∀ x, HasDerivAt q1 (q2 x) x) ∧
      (∀ x, HasDerivAt p2 (p3 x) x) ∧ (∀ x, HasDerivAt q2 (q3 x) x) := by
  have hpq' := (isLaxODESolution_iff ..).mp hpq
  have hjet0 := hasDerivAt_lax_jet3_zero hU hpq
  exact hasDerivAt_lax_inhom_jet3 hU
    (f := p) (f1 := fun x ↦ lam * p x + (U x : ℂ) * q x + 0)
    (f2 := fun x ↦ lam * (lam * p x + (U x : ℂ) * q x + 0) + ((deriv U x : ℝ) : ℂ) * q x +
      (U x : ℂ) * (-(U x : ℂ) * p x - lam * q x + 0) + 0)
    (g := fun x ↦ -q x) (g1 := fun x ↦ -(-(U x : ℂ) * p x - lam * q x + 0))
    (g2 := fun x ↦ -(-((deriv U x : ℝ) : ℂ) * p x -
      (U x : ℂ) * (lam * p x + (U x : ℂ) * q x + 0) -
      lam * (-(U x : ℂ) * p x - lam * q x + 0) + 0))
    (fun x ↦ (hpq₁ x).1) (fun x ↦ by simpa [sub_eq_add_neg] using (hpq₁ x).2)
    (fun x ↦ by simpa using (hpq' x).1) hjet0.1
    (fun x ↦ (by simpa using (hpq' x).2 : HasDerivAt q _ x).neg)
    (fun x ↦ (hjet0.2.1 x).neg)

/-! ### 2. Constructing Generalized Squared Eigenfunctions for Single, Double, and Triple Roots -/

private lemma build_lax_root0 {c b d L : ℝ} {U : ℝ → ℝ} (hL : 0 < L)
    (hper : Function.Periodic U L) (heven : ∀ x : ℝ, U (-x) = U x)
    (hprof : IsTravelingProfile2 c b U) (hinv : IsFirstOrderInvariant c b d U)
    {Ω lam : ℂ} (hΩ : Ω ≠ 0) (hP : charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam = Ω ^ 2)
    (hnot : lam ∉ laxSpectrum U) :
    ∃ (useA : Bool) (p q : ℝ → ℂ) (ρ : ℂ),
      scaleS0 useA (c : ℂ) (U 0 : ℂ) Ω lam ≠ 0 ∧
      p 0 = initVec useA (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω lam 0 ∧
      q 0 = initVec useA (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω lam 1 ∧
      IsSeparatedLaxEigenfunction c U lam Ω p q ∧
      ρ ≠ 0 ∧ ‖ρ‖ ≠ 1 ∧
      (∀ x : ℝ, p (x + L) = ρ * p x ∧ q (x + L) = ρ * q x) ∧
      IsStabilityEigenfunction c U (2 * Ω) (squaredEigenfunction p q) ∧
      (∀ x : ℝ, squaredEigenfunction p q (x + L) = ρ ^ 2 * squaredEigenfunction p q x) ∧
      ![squaredEigenfunction p q 0, deriv (squaredEigenfunction p q) 0,
        iteratedDeriv 2 (squaredEigenfunction p q) 0] =
        scaleS0 useA (c : ℂ) (U 0 : ℂ) Ω lam • basisV (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω (lam ^ 2) := by
  have hprof' := (isTravelingProfile2_iff c b U).mp hprof
  obtain ⟨hU'0, h40, h50⟩ := even_profile_at0_equations heven hprof hinv
  obtain ⟨useA, hs0⟩ := exists_useA_scaleS0_ne_zero (c : ℂ) (U 0 : ℂ) hΩ lam
  let M : ℝ → (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) := fun x ↦ matCLM (laxL (U x : ℂ) lam)
  have hM : Continuous M := continuous_laxCLM hprof'.1 lam
  let v₀ : Fin 2 → ℂ := initVec useA (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω lam
  let Ψ : ℝ → Fin 2 → ℂ := fun x ↦ TauCeti.dysonSeriesLeft M x v₀
  have hΨ0 : Ψ 0 = v₀ := by simp [Ψ, TauCeti.dysonSeriesLeft_zero]
  have hΨd : ∀ x : ℝ, HasDerivAt Ψ (laxL (U x : ℂ) lam *ᵥ Ψ x) x := fun x ↦ by
    simpa [M, Ψ, matCLM_apply] using TauCeti.hasDerivAt_dysonSeriesLeft_apply hM v₀ x
  let p : ℝ → ℂ := fun x ↦ Ψ x 0
  let q : ℝ → ℂ := fun x ↦ Ψ x 1
  have hΨ_eq : ∀ x : ℝ, (![p x, q x] : Fin 2 → ℂ) = Ψ x := fun x ↦ by
    ext i; fin_cases i <;> rfl
  have hpq : IsLaxODESolution U lam p q := (isLaxODESolution_iff ..).mpr fun x ↦ by
    have h0 := hasDerivAt_pi.mp (hΨd x) 0
    have h1 := hasDerivAt_pi.mp (hΨd x) 1
    exact ⟨by simpa [p, q, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0,
      by simpa [p, q, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using h1⟩
  have hpq' := (isLaxODESolution_iff ..).mp hpq
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun x ↦
    travelingLaxA (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ)
      ((iteratedDeriv 2 U x : ℝ) : ℂ) lam
  have hA0_eig : A 0 *ᵥ Ψ 0 = Ω • Ψ 0 := by
    rw [hΨ0]; simp only [A, hU'0, Complex.ofReal_zero]
    exact initVec_eigenvector_at0 useA h40 h50 hP
  have hAeig : ∀ x : ℝ, A x *ᵥ Ψ x = Ω • Ψ x := fun x ↦ by
    let w : ℝ → Fin 2 → ℂ := fun y ↦ A y *ᵥ Ψ y - Ω • Ψ y
    have hw0 : w 0 = 0 := sub_eq_zero.mpr hA0_eig
    have hwd : ∀ y : ℝ, HasDerivAt w (laxL (U y : ℂ) lam *ᵥ w y) y := fun y ↦ by
      have hd1 := rev_hasDerivAt_matMulVec (rev_hasDerivAt_travelingLaxA_entry hprof lam y) (hΨd y)
      have hd2 := (hΨd y).const_smul Ω
      refine (hd1.fun_sub hd2).congr_deriv ?_
      simp only [w, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
        ← Matrix.mulVec_mulVec]
      abel
    exact sub_eq_zero.mp (eq_zero_of_laxODE_zero hprof'.1 hwd hw0 x)
  have hsep : IsSeparatedLaxEigenfunction c U lam Ω p q :=
    (isSeparatedLaxEigenfunction_iff ..).mpr ⟨hpq, fun x ↦ by rw [hΨ_eq x]; exact hAeig x⟩
  have hjet : ![squaredEigenfunction p q 0, deriv (squaredEigenfunction p q) 0,
      iteratedDeriv 2 (squaredEigenfunction p q) 0] =
      scaleS0 useA (c : ℂ) (U 0 : ℂ) Ω lam • basisV (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω (lam ^ 2) := by
    obtain ⟨hU1, _⟩ := rev_contDiff_two_hasDerivAt hprof'.1
    have hp0 : p 0 = v₀ 0 := congr_fun hΨ0 0
    have hq0 : q 0 = v₀ 1 := congr_fun hΨ0 1
    have hdp0 : HasDerivAt p (lam * p 0 + (U 0 : ℂ) * q 0) 0 := (hpq' 0).1
    have hdq0 : HasDerivAt q (-(U 0 : ℂ) * p 0 - lam * q 0) 0 := (hpq' 0).2
    have hdu : deriv (squaredEigenfunction p q) 0 =
        2 * p 0 * (lam * p 0 + (U 0 : ℂ) * q 0) - 2 * q 0 * (-(U 0 : ℂ) * p 0 - lam * q 0) := by
      rw [squaredEigenfunction_def]
      have hd := ((hdp0.pow 2).fun_sub (hdq0.pow 2)).deriv
      convert hd using 1; ring
    have hd2u : iteratedDeriv 2 (squaredEigenfunction p q) 0 =
        2 * (lam * p 0 + (U 0 : ℂ) * q 0) ^ 2 +
          2 * p 0 * (lam ^ 2 * p 0 - (U 0 : ℂ) ^ 2 * p 0) -
        (2 * (-(U 0 : ℂ) * p 0 - lam * q 0) ^ 2 +
          2 * q 0 * (lam ^ 2 * q 0 - (U 0 : ℂ) ^ 2 * q 0)) := by
      have hp_c3 := hpq.contDiff_three hprof'.1
      have h1p : ∀ y, HasDerivAt p (deriv p y) y := fun y ↦ by
        rw [(hpq' y).1.deriv]; exact (hpq' y).1
      have h1q : ∀ y, HasDerivAt q (deriv q y) y := fun y ↦ by
        rw [(hpq' y).2.deriv]; exact (hpq' y).2
      have h2p := hpq.hasDerivAt_deriv_p hU1
      have h2q := hpq.hasDerivAt_deriv_q hU1
      have hsqp : iteratedDeriv 2 (fun y ↦ p y ^ 2) 0 =
          2 * (lam * p 0 + (U 0 : ℂ) * q 0) ^ 2 +
            2 * p 0 * (lam ^ 2 * p 0 - (U 0 : ℂ) ^ 2 * p 0) := by
        have h := iteratedDeriv_two_mul h1p h2p h1p h2p 0
        simp only [sq] at h ⊢
        rw [h, (hpq' 0).1.deriv, hU'0]; push_cast; ring
      have hsqq : iteratedDeriv 2 (fun y ↦ q y ^ 2) 0 =
          2 * (-(U 0 : ℂ) * p 0 - lam * q 0) ^ 2 +
            2 * q 0 * (lam ^ 2 * q 0 - (U 0 : ℂ) ^ 2 * q 0) := by
        have h := iteratedDeriv_two_mul h1q h2q h1q h2q 0
        simp only [sq] at h ⊢
        rw [h, (hpq' 0).2.deriv, hU'0]; push_cast; ring
      rw [squaredEigenfunction_def,
        iteratedDeriv_fun_sub ((hp_c3.1.pow 2).of_le (by norm_num)).contDiffAt
          ((hp_c3.2.pow 2).of_le (by norm_num)).contDiffAt, hsqp, hsqq]
    rw [charPolyP_apply] at hP
    cases useA
    · refine fin3_ext ?_ ?_ ?_ <;>
        simp only [squaredEigenfunction_apply, hdu, hd2u, hp0, hq0, v₀,
          initVec_false_zero, initVec_false_one, scaleS0_false,
          basisV_zero, basisV_one, basisV_two, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · linear_combination 4 * lam ^ 2 * h50 + hP
      · linear_combination -8 * lam ^ 3 * h50 - 2 * lam * hP
      · linear_combination 16 * lam ^ 2 * (lam ^ 2 - (U 0 : ℂ) ^ 2) * h50 +
          4 * (lam ^ 2 - (U 0 : ℂ) ^ 2) * hP
    · refine fin3_ext ?_ ?_ ?_ <;>
        simp only [squaredEigenfunction_apply, hdu, hd2u, hp0, hq0, v₀,
          initVec_true_zero, initVec_true_one, scaleS0_true,
          basisV_zero, basisV_one, basisV_two, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · linear_combination -4 * lam ^ 2 * h50 - hP
      · linear_combination -8 * lam ^ 3 * h50 - 2 * lam * hP
      · linear_combination -16 * lam ^ 2 * (lam ^ 2 - (U 0 : ℂ) ^ 2) * h50 -
          4 * (lam ^ 2 - (U 0 : ℂ) ^ 2) * hP
  have hΨ0_ne : Ψ 0 ≠ 0 := by
    intro h0
    have hu0 : squaredEigenfunction p q 0 = 0 := by
      simp [squaredEigenfunction_apply, p, q, congr_fun h0 0, congr_fun h0 1]
    have hu0' := congr_fun hjet 0
    simp only [hu0, Pi.smul_apply, smul_eq_mul, basisV_zero, Matrix.cons_val_zero] at hu0'
    exact mul_ne_zero hs0 hΩ hu0'.symm
  have hAL_eig : A 0 *ᵥ Ψ L = Ω • Ψ L := by
    have h1 := hAeig L
    have hperA : A L = A 0 := by simpa [A] using periodic_travelingLaxA hper hprof lam 0
    rwa [hperA] at h1
  obtain ⟨ρ, hρ⟩ := exists_smul_of_traceless_eigenvector hΩ
    (trace_travelingLaxA (c : ℂ) (U 0 : ℂ) ((deriv U 0 : ℝ) : ℂ)
      ((iteratedDeriv 2 U 0 : ℝ) : ℂ) lam)
    hΨ0_ne hA0_eig hAL_eig
  have hΨ_shift : ∀ x : ℝ, Ψ (x + L) = ρ • Ψ x := fun x ↦ by
    let w : ℝ → Fin 2 → ℂ := fun y ↦ Ψ (y + L) - ρ • Ψ y
    have hw0 : w 0 = 0 := by simp [w, hρ]
    have hwd : ∀ y : ℝ, HasDerivAt w (laxL (U y : ℂ) lam *ᵥ w y) y := fun y ↦ by
      have hd1 : HasDerivAt (fun z ↦ Ψ (z + L)) (laxL (U y : ℂ) lam *ᵥ Ψ (y + L)) y := by
        simpa [hper y] using (hΨd (y + L)).comp_add_const y L
      have hd2 := (hΨd y).const_smul ρ
      refine (hd1.fun_sub hd2).congr_deriv ?_
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul]
    exact sub_eq_zero.mp (eq_zero_of_laxODE_zero hprof'.1 hwd hw0 x)
  have hρ_ne : ρ ≠ 0 := by
    intro h0
    have hL0 : Ψ L = 0 := by rw [hρ, h0, zero_smul]
    have hwd : ∀ y : ℝ, HasDerivAt (fun z ↦ Ψ (z + L)) (laxL (U y : ℂ) lam *ᵥ Ψ (y + L)) y :=
      fun y ↦ by
        simpa [hper y] using (hΨd (y + L)).comp_add_const y L
    have hzero := eq_zero_of_laxODE_zero hprof'.1 hwd (by simpa using hL0) (-L)
    simp only [neg_add_cancel] at hzero
    exact hΨ0_ne hzero
  have hρ_norm : ‖ρ‖ ≠ 1 := by
    intro hn
    apply hnot; rw [mem_laxSpectrum_iff_bounded]
    have hp_cont : Continuous p := continuous_iff_continuousAt.mpr fun x ↦ (hpq' x).1.continuousAt
    have hq_cont : Continuous q := continuous_iff_continuousAt.mpr fun x ↦ (hpq' x).2.continuousAt
    have hne : ∃ x : ℝ, p x ≠ 0 ∨ q x ≠ 0 := by
      refine ⟨0, ?_⟩
      by_contra h; push Not at h
      exact hΨ0_ne (by ext i; fin_cases i <;> [exact h.1; exact h.2])
    exact ⟨p, q, hne,
      rev_isBoundedScalar_of_periodic_norm hL hp_cont (fun x ↦ by
        simp [p, hΨ_shift x, hn]),
      rev_isBoundedScalar_of_periodic_norm hL hq_cont (fun x ↦ by
        simp [q, hΨ_shift x, hn]), hpq⟩
  refine ⟨useA, p, q, ρ, hs0, congr_fun hΨ0 0, congr_fun hΨ0 1, hsep, hρ_ne, hρ_norm,
    fun x ↦ ⟨congr_fun (hΨ_shift x) 0, congr_fun (hΨ_shift x) 1⟩,
    isStabilityEigenfunction_squaredEigenfunction hsep hprof'.1, fun x ↦ ?_, hjet⟩
  simp only [squaredEigenfunction_apply, p, q, hΨ_shift x, Pi.smul_apply, smul_eq_mul]; ring

private lemma build_lax_root1 {c b d L : ℝ} {U : ℝ → ℝ} (hper : Function.Periodic U L)
    (heven : ∀ x : ℝ, U (-x) = U x) (hprof : IsTravelingProfile2 c b U)
    (hinv : IsFirstOrderInvariant c b d U) {Ω lam ρ : ℂ} (useA : Bool) {p q : ℝ → ℂ}
    (hΩ : Ω ≠ 0) (hs0 : scaleS0 useA (c : ℂ) (U 0 : ℂ) Ω lam ≠ 0)
    (hP : charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam = Ω ^ 2)
    (hQ1 : 48 * lam ^ 4 - 16 * (c : ℂ) * lam ^ 2 + ((c : ℂ) ^ 2 + 4 * (d : ℂ)) = 0)
    (hp0 : p 0 = initVec useA (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω lam 0)
    (hq0 : q 0 = initVec useA (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω lam 1)
    (hsep : IsSeparatedLaxEigenfunction c U lam Ω p q)
    (hsh : ∀ x : ℝ, p (x + L) = ρ * p x ∧ q (x + L) = ρ * q x) :
    ∃ (p₁ q₁ : ℝ → ℂ) (μ₁ : ℂ),
      p₁ 0 = initVec1 useA (c : ℂ) (U 0 : ℂ) lam 0 ∧
      q₁ 0 = initVec1 useA (c : ℂ) (U 0 : ℂ) lam 1 ∧
      (∀ x : ℝ, HasDerivAt p₁ (lam * p₁ x + (U x : ℂ) * q₁ x + p x) x ∧
        HasDerivAt q₁ (-(U x : ℂ) * p₁ x - lam * q₁ x - q x) x) ∧
      (∀ x : ℝ,
        travelingLaxA (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ)
            ((iteratedDeriv 2 U x : ℝ) : ℂ) lam *ᵥ ![p₁ x, q₁ x] +
          travelingLaxA1 (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ) lam *ᵥ ![p x, q x] =
          Ω • ![p₁ x, q₁ x]) ∧
      (∀ x : ℝ, p₁ (x + L) = ρ * p₁ x + μ₁ * p x ∧ q₁ (x + L) = ρ * q₁ x + μ₁ * q x) ∧
      let u₁ : ℝ → ℂ := fun x ↦ 2 * (p x * p₁ x - q x * q₁ x)
      IsStabilityEigenfunction c U (2 * Ω) u₁ ∧
      (∀ x : ℝ, u₁ (x + L) = (2 * ρ * μ₁) * squaredEigenfunction p q x + ρ ^ 2 * u₁ x) ∧
      ∃ a : ℂ, ![u₁ 0, deriv u₁ 0, iteratedDeriv 2 u₁ 0] =
        a • basisV (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω (lam ^ 2) +
          (2 * lam * scaleS0 useA (c : ℂ) (U 0 : ℂ) Ω lam) •
            basisV1 (c : ℂ) (U 0 : ℂ) Ω (lam ^ 2) := by
  have hprof' := (isTravelingProfile2_iff c b U).mp hprof
  have hsep' := (isSeparatedLaxEigenfunction_iff ..).mp hsep
  have hpq := (isLaxODESolution_iff ..).mp hsep'.1
  obtain ⟨hU'0, h40, h50⟩ := even_profile_at0_equations heven hprof hinv
  let M : ℝ → (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) := fun x ↦ matCLM (laxL (U x : ℂ) lam)
  have hM : Continuous M := continuous_laxCLM hprof'.1 lam
  let Ψ : ℝ → Fin 2 → ℂ := fun x ↦ ![p x, q x]
  have hΨd := hasDerivAt_laxVec hsep'.1
  have hΨ_cont : Continuous Ψ := continuous_iff_continuousAt.mpr fun x ↦ (hΨd x).continuousAt
  let f₁ : ℝ → Fin 2 → ℂ := fun x ↦ laxL1 *ᵥ Ψ x
  have hf₁ : Continuous f₁ := by
    simpa [f₁, Function.comp_def, matCLM_apply] using (matCLM laxL1).continuous.comp hΨ_cont
  let v₁ : Fin 2 → ℂ := initVec1 useA (c : ℂ) (U 0 : ℂ) lam
  let Ψ₁ : ℝ → Fin 2 → ℂ := fun x ↦
    TauCeti.dysonSeriesLeft M x (v₁ + ∫ s in (0 : ℝ)..x, TauCeti.dysonSeries (-M) s (f₁ s))
  have hΨ₁0 : Ψ₁ 0 = v₁ := by
    simp [Ψ₁, TauCeti.dysonSeriesLeft_zero, intervalIntegral.integral_same]
  have hΨ₁d : ∀ x : ℝ, HasDerivAt Ψ₁ (laxL (U x : ℂ) lam *ᵥ Ψ₁ x + laxL1 *ᵥ Ψ x) x := fun x ↦ by
    simpa [M, Ψ₁, f₁, matCLM_apply] using
      TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hM hf₁ v₁ x
  let p₁ : ℝ → ℂ := fun x ↦ Ψ₁ x 0
  let q₁ : ℝ → ℂ := fun x ↦ Ψ₁ x 1
  have hΨ₁_eq : ∀ x : ℝ, (![p₁ x, q₁ x] : Fin 2 → ℂ) = Ψ₁ x := fun x ↦ by
    ext i; fin_cases i <;> rfl
  have hpq₁ : ∀ x : ℝ, HasDerivAt p₁ (lam * p₁ x + (U x : ℂ) * q₁ x + p x) x ∧
      HasDerivAt q₁ (-(U x : ℂ) * p₁ x - lam * q₁ x - q x) x := fun x ↦ by
    have hc := hasDerivAt_components_of_lax_inhom hΨ₁d x
    exact ⟨by simpa [p₁, q₁, Ψ] using hc.1, by simpa [p₁, q₁, Ψ, sub_eq_add_neg] using hc.2⟩
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun x ↦
    travelingLaxA (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ)
      ((iteratedDeriv 2 U x : ℝ) : ℂ) lam
  let A₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun x ↦
    travelingLaxA1 (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ) lam
  have hΨ0_eq : Ψ 0 = initVec useA (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω lam := by
    ext i; fin_cases i <;> [exact hp0; exact hq0]
  have hA₁_rel : ∀ x : ℝ, A x *ᵥ Ψ₁ x + A₁ x *ᵥ Ψ x = Ω • Ψ₁ x := fun x ↦ by
    let w : ℝ → Fin 2 → ℂ := fun y ↦ A y *ᵥ Ψ₁ y + A₁ y *ᵥ Ψ y - Ω • Ψ₁ y
    have hw0 : w 0 = 0 := by
      refine sub_eq_zero.mpr ?_
      rw [hΨ₁0, hΨ0_eq]; simp only [A, A₁, hU'0, Complex.ofReal_zero]
      exact initVec1_relation_at0 useA h40 h50 hQ1
    have hwd : ∀ y : ℝ, HasDerivAt w (laxL (U y : ℂ) lam *ᵥ w y) y := fun y ↦ by
      have hd1 := rev_hasDerivAt_matMulVec (rev_hasDerivAt_travelingLaxA_entry hprof lam y) (hΨ₁d y)
      have hd2 := rev_hasDerivAt_matMulVec
        (hasDerivAt_travelingLaxA1_entry (c := c) hprof'.1 lam y) (hΨd y)
      have hd3 := (hΨ₁d y).const_smul Ω
      refine ((hd1.fun_add hd2).fun_sub hd3).congr_deriv ?_
      have hAΨ : A y *ᵥ Ψ y = Ω • Ψ y := hsep'.2 y
      dsimp only [w, A, A₁, Ψ] at hAΨ ⊢
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
        Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, smul_add, hAΨ]
      abel
    exact sub_eq_zero.mp (eq_zero_of_laxODE_zero hprof'.1 hwd hw0 x)
  have hΨ_sh : ∀ x : ℝ, Ψ (x + L) = ρ • Ψ x := fun x ↦ by
    ext i; fin_cases i <;> [exact (hsh x).1; exact (hsh x).2]
  have hΨ0_ne : Ψ 0 ≠ 0 := initVec_vec_ne_zero hΩ hs0 h50 hP hp0 hq0
  have hΔ_eig : A 0 *ᵥ (Ψ₁ L - ρ • Ψ₁ 0) = Ω • (Ψ₁ L - ρ • Ψ₁ 0) := by
    have hperA : A L = A 0 := by simpa [A] using periodic_travelingLaxA hper hprof lam 0
    have hperA1 : A₁ L = A₁ 0 := by
      have hU0 : U L = U 0 := by simpa using hper 0
      have hU'L : deriv U L = deriv U 0 := by simpa using rev_periodic_deriv_of_periodic hper 0
      simp only [A₁, hU0, hU'L]
    have hL1 := hA₁_rel (0 + L)
    rw [hΨ_sh 0] at hL1
    simp only [zero_add] at hL1
    rw [hperA, hperA1] at hL1
    have h01 := hA₁_rel 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub]
    have hL' : A 0 *ᵥ Ψ₁ L = Ω • Ψ₁ L - ρ • (A₁ 0 *ᵥ Ψ 0) := by
      rw [Matrix.mulVec_smul] at hL1; exact eq_sub_of_add_eq hL1
    have h0' : A 0 *ᵥ Ψ₁ 0 = Ω • Ψ₁ 0 - A₁ 0 *ᵥ Ψ 0 := eq_sub_of_add_eq h01
    rw [hL', h0', smul_sub, smul_comm ρ Ω]; abel
  obtain ⟨μ₁, hμ₁⟩ := exists_smul_of_traceless_eigenvector hΩ
    (trace_travelingLaxA (c : ℂ) (U 0 : ℂ) ((deriv U 0 : ℝ) : ℂ)
      ((iteratedDeriv 2 U 0 : ℝ) : ℂ) lam)
    hΨ0_ne (hsep'.2 0) hΔ_eig
  have hΨ₁_sh : ∀ x : ℝ, Ψ₁ (x + L) = ρ • Ψ₁ x + μ₁ • Ψ x := fun x ↦ by
    let w : ℝ → Fin 2 → ℂ := fun y ↦ Ψ₁ (y + L) - ρ • Ψ₁ y - μ₁ • Ψ y
    have hw0 : w 0 = 0 := by simp [w, hμ₁]
    have hwd : ∀ y : ℝ, HasDerivAt w (laxL (U y : ℂ) lam *ᵥ w y) y := fun y ↦ by
      have hd1 : HasDerivAt (fun z ↦ Ψ₁ (z + L))
          (laxL (U y : ℂ) lam *ᵥ Ψ₁ (y + L) + laxL1 *ᵥ (ρ • Ψ y)) y := by
        simpa [hper y, hΨ_sh y] using (hΨ₁d (y + L)).comp_add_const y L
      have hd2 := (hΨ₁d y).const_smul ρ
      have hd3 := (hΨd y).const_smul μ₁
      refine ((hd1.fun_sub hd2).fun_sub hd3).congr_deriv ?_
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_add]; abel
    have hz := eq_zero_of_laxODE_zero hprof'.1 hwd hw0 x
    ext i; have hzi := congr_fun hz i
    simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hzi ⊢
    linear_combination hzi
  have hpc3 := hsep'.1.contDiff_three hprof'.1
  have hp₁c3 : ContDiff ℝ 3 p₁ ∧ ContDiff ℝ 3 q₁ :=
    contDiff_three_of_hasDerivAt_lax_inhom hprof'.1 (hpc3.1.of_le (by norm_num))
      (hpc3.2.neg.of_le (by norm_num))
      (fun x ↦ (hpq₁ x).1) (fun x ↦ by simpa [sub_eq_add_neg] using (hpq₁ x).2)
  have hjet0 := hasDerivAt_lax_jet3_zero hprof'.1 hsep'.1
  have hjet1 := hasDerivAt_lax_jet3_one hprof'.1 hsep'.1 hpq₁
  have hu1_stab : IsStabilityEigenfunction c U (2 * Ω) (fun x ↦ 2 * (p x * p₁ x - q x * q₁ x)) := by
    rw [isStabilityEigenfunction_iff]
    refine ⟨contDiff_const.mul ((hpc3.1.mul hp₁c3.1).sub (hpc3.2.mul hp₁c3.2)), fun x ↦ ?_⟩
    have hd1 : deriv (fun y ↦ 2 * (p y * p₁ y - q y * q₁ y)) x =
        2 * ((lam * p x + (U x : ℂ) * q x) * p₁ x +
          p x * (lam * p₁ x + (U x : ℂ) * q₁ x + p x) -
          ((-(U x : ℂ) * p x - lam * q x) * q₁ x +
          q x * (-(U x : ℂ) * p₁ x - lam * q₁ x - q x))) := by
      have hd := ((((hpq x).1.mul (hpq₁ x).1).fun_sub
        ((hpq x).2.mul (hpq₁ x).2)).const_mul 2).deriv
      convert hd using 1
    have hd3p := iteratedDeriv_three_mul
      (fun y ↦ by simpa using (hpq y).1) hjet0.1 hjet0.2.2.1
      (fun y ↦ (hpq₁ y).1) hjet1.1 hjet1.2.2.1 x
    have hd3q := iteratedDeriv_three_mul
      (fun y ↦ by simpa using (hpq y).2) hjet0.2.1 hjet0.2.2.2
      (fun y ↦ by simpa [sub_eq_add_neg] using (hpq₁ y).2) hjet1.2.1 hjet1.2.2.2 x
    have hd3 : iteratedDeriv 3 (fun y ↦ 2 * (p y * p₁ y - q y * q₁ y)) x =
        2 * (iteratedDeriv 3 (fun y ↦ p y * p₁ y) x - iteratedDeriv 3 (fun y ↦ q y * q₁ y) x) := by
      rw [iteratedDeriv_const_mul_field,
        iteratedDeriv_fun_sub (hpc3.1.mul hp₁c3.1).contDiffAt (hpc3.2.mul hp₁c3.2).contDiffAt]
    have he0 := congr_fun (hsep'.2 x) 0
    have he1 := congr_fun (hsep'.2 x) 1
    have hf0 := congr_fun (hA₁_rel x) 0
    have hf1 := congr_fun (hA₁_rel x) 1
    simp only [A, A₁, Ψ, Ψ₁, travelingLaxA1_apply_zero_zero, travelingLaxA1_apply_zero_one,
      travelingLaxA1_apply_one_zero, travelingLaxA1_apply_one_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      travelingLaxA_apply_zero_zero, travelingLaxA_apply_zero_one, travelingLaxA_apply_one_zero,
      travelingLaxA_apply_one_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he0 he1 hf0 hf1
    rw [hd3, hd3p, hd3q, hd1]
    dsimp only [p₁, q₁]
    linear_combination -2 * Ψ₁ x 0 * he0 + 2 * Ψ₁ x 1 * he1 - 2 * p x * hf0 + 2 * q x * hf1
  refine ⟨p₁, q₁, μ₁, congr_fun hΨ₁0 0, congr_fun hΨ₁0 1, hpq₁,
    fun x ↦ by rw [hΨ₁_eq x]; exact hA₁_rel x,
    fun x ↦ ⟨congr_fun (hΨ₁_sh x) 0, congr_fun (hΨ₁_sh x) 1⟩, hu1_stab, fun x ↦ ?_,
    -2 * (12 * lam ^ 2 + (2 * (U 0 : ℂ) ^ 2 - (c : ℂ))), ?_⟩
  · have hpx := (hsh x).1; have hqx := (hsh x).2
    have hp1x : p₁ (x + L) = ρ * p₁ x + μ₁ * p x := congr_fun (hΨ₁_sh x) 0
    have hq1x : q₁ (x + L) = ρ * q₁ x + μ₁ * q x := congr_fun (hΨ₁_sh x) 1
    simp only [squaredEigenfunction_apply, hpx, hqx, hp1x, hq1x]; ring
  · have hdu1 : deriv (fun y ↦ 2 * (p y * p₁ y - q y * q₁ y)) 0 =
        2 * ((lam * p 0 + (U 0 : ℂ) * q 0) * p₁ 0 +
          p 0 * (lam * p₁ 0 + (U 0 : ℂ) * q₁ 0 + p 0) -
          ((-(U 0 : ℂ) * p 0 - lam * q 0) * q₁ 0 +
          q 0 * (-(U 0 : ℂ) * p₁ 0 - lam * q₁ 0 - q 0))) := by
      have hd := ((((hpq 0).1.mul (hpq₁ 0).1).fun_sub
        ((hpq 0).2.mul (hpq₁ 0).2)).const_mul 2).deriv
      convert hd using 1
    have hd2p := iteratedDeriv_two_mul
      (fun y ↦ by simpa using (hpq y).1) hjet0.1 (fun y ↦ (hpq₁ y).1) hjet1.1 0
    have hd2q := iteratedDeriv_two_mul
      (fun y ↦ by simpa using (hpq y).2) hjet0.2.1
      (fun y ↦ by simpa [sub_eq_add_neg] using (hpq₁ y).2) hjet1.2.1 0
    have hd2u1 : iteratedDeriv 2 (fun y ↦ 2 * (p y * p₁ y - q y * q₁ y)) 0 =
        2 * (iteratedDeriv 2 (fun y ↦ p y * p₁ y) 0 - iteratedDeriv 2 (fun y ↦ q y * q₁ y) 0) := by
      rw [iteratedDeriv_const_mul_field,
        iteratedDeriv_fun_sub ((hpc3.1.mul hp₁c3.1).of_le (by norm_num)).contDiffAt
          ((hpc3.2.mul hp₁c3.2).of_le (by norm_num)).contDiffAt]
    have hp10 : p₁ 0 = v₁ 0 := congr_fun hΨ₁0 0
    have hq10 : q₁ 0 = v₁ 1 := congr_fun hΨ₁0 1
    rw [charPolyP_apply] at hP
    cases useA
    · refine fin3_ext ?_ ?_ ?_ <;>
        simp only [hdu1, hd2u1, hd2p, hd2q, hp0, hq0, hp10, hq10, v₁, hU'0, Complex.ofReal_zero,
          initVec_false_zero, initVec_false_one, initVec1_false_zero, initVec1_false_one,
          scaleS0_false, basisV_zero, basisV_one, basisV_two,
          basisV1_zero, basisV1_one, basisV1_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · linear_combination 8 * lam * h50 + 2 * lam * hQ1
      · linear_combination -8 * lam ^ 2 * h50 - 2 * hP - 16 * lam ^ 2 * h50 - 4 * lam ^ 2 * hQ1
      · linear_combination 32 * lam * (lam ^ 2 - (U 0 : ℂ) ^ 2) * h50 +
          8 * lam * (lam ^ 2 - (U 0 : ℂ) ^ 2) * hQ1 + 32 * lam ^ 3 * h50 + 8 * lam * hP
    · refine fin3_ext ?_ ?_ ?_ <;>
        simp only [hdu1, hd2u1, hd2p, hd2q, hp0, hq0, hp10, hq10, v₁, hU'0, Complex.ofReal_zero,
          initVec_true_zero, initVec_true_one, initVec1_true_zero, initVec1_true_one,
          scaleS0_true, basisV_zero, basisV_one, basisV_two,
          basisV1_zero, basisV1_one, basisV1_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · linear_combination -8 * lam * h50 - 2 * lam * hQ1
      · linear_combination -8 * lam ^ 2 * h50 - 2 * hP - 16 * lam ^ 2 * h50 - 4 * lam ^ 2 * hQ1
      · linear_combination -32 * lam * (lam ^ 2 - (U 0 : ℂ) ^ 2) * h50 -
          8 * lam * (lam ^ 2 - (U 0 : ℂ) ^ 2) * hQ1 - 32 * lam ^ 3 * h50 - 8 * lam * hP

private lemma build_lax_root2 {c b d L : ℝ} {U : ℝ → ℝ} (hper : Function.Periodic U L)
    (heven : ∀ x : ℝ, U (-x) = U x) (hprof : IsTravelingProfile2 c b U)
    (hinv : IsFirstOrderInvariant c b d U) {Ω lam ρ μ₁ : ℂ} (useA : Bool) {p q p₁ q₁ : ℝ → ℂ}
    (hΩ : Ω ≠ 0) (hs0 : scaleS0 useA (c : ℂ) (U 0 : ℂ) Ω lam ≠ 0)
    (hP : charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam = Ω ^ 2)
    (hQ1 : 48 * lam ^ 4 - 16 * (c : ℂ) * lam ^ 2 + ((c : ℂ) ^ 2 + 4 * (d : ℂ)) = 0)
    (hQ2 : 96 * lam ^ 2 - 16 * (c : ℂ) = 0)
    (hp0 : p 0 = initVec useA (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω lam 0)
    (hq0 : q 0 = initVec useA (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω lam 1)
    (hp10 : p₁ 0 = initVec1 useA (c : ℂ) (U 0 : ℂ) lam 0)
    (hq10 : q₁ 0 = initVec1 useA (c : ℂ) (U 0 : ℂ) lam 1)
    (hsep : IsSeparatedLaxEigenfunction c U lam Ω p q)
    (hpq₁ : ∀ x : ℝ, HasDerivAt p₁ (lam * p₁ x + (U x : ℂ) * q₁ x + p x) x ∧
      HasDerivAt q₁ (-(U x : ℂ) * p₁ x - lam * q₁ x - q x) x)
    (hA₁_rel : ∀ x : ℝ,
      travelingLaxA (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ)
          ((iteratedDeriv 2 U x : ℝ) : ℂ) lam *ᵥ ![p₁ x, q₁ x] +
        travelingLaxA1 (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ) lam *ᵥ ![p x, q x] =
        Ω • ![p₁ x, q₁ x])
    (hsh : ∀ x : ℝ, p (x + L) = ρ * p x ∧ q (x + L) = ρ * q x)
    (hsh₁ : ∀ x : ℝ, p₁ (x + L) = ρ * p₁ x + μ₁ * p x ∧ q₁ (x + L) = ρ * q₁ x + μ₁ * q x) :
    ∃ (u₂ : ℝ → ℂ) (a₂₀ a₂₁ f g : ℂ),
      IsStabilityEigenfunction c U (2 * Ω) u₂ ∧
      (∀ x : ℝ, u₂ (x + L) = a₂₀ * squaredEigenfunction p q x +
        a₂₁ * (2 * (p x * p₁ x - q x * q₁ x)) + ρ ^ 2 * u₂ x) ∧
      ![u₂ 0, deriv u₂ 0, iteratedDeriv 2 u₂ 0] =
        f • basisV (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω (lam ^ 2) +
          g • basisV1 (c : ℂ) (U 0 : ℂ) Ω (lam ^ 2) +
          (4 * lam ^ 2 * scaleS0 useA (c : ℂ) (U 0 : ℂ) Ω lam) • basisV2 := by
  have hprof' := (isTravelingProfile2_iff c b U).mp hprof
  have hsep' := (isSeparatedLaxEigenfunction_iff ..).mp hsep
  have hpq := (isLaxODESolution_iff ..).mp hsep'.1
  obtain ⟨hU'0, h40, h50⟩ := even_profile_at0_equations heven hprof hinv
  let M : ℝ → (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) := fun x ↦ matCLM (laxL (U x : ℂ) lam)
  have hM : Continuous M := continuous_laxCLM hprof'.1 lam
  let Ψ : ℝ → Fin 2 → ℂ := fun x ↦ ![p x, q x]
  let Ψ₁ : ℝ → Fin 2 → ℂ := fun x ↦ ![p₁ x, q₁ x]
  have hΨd := hasDerivAt_laxVec hsep'.1
  have hΨ₁d : ∀ x : ℝ, HasDerivAt Ψ₁ (laxL (U x : ℂ) lam *ᵥ Ψ₁ x + laxL1 *ᵥ Ψ x) x := fun x ↦
    hasDerivAt_pi.mpr fun i ↦ by
      match i with
      | 0 => simpa [Ψ, Ψ₁, laxL_mulVec, laxL1_mulVec] using (hpq₁ x).1
      | 1 => simpa [Ψ, Ψ₁, laxL_mulVec, laxL1_mulVec, sub_eq_add_neg] using (hpq₁ x).2
  have hΨ₁_cont : Continuous Ψ₁ := continuous_iff_continuousAt.mpr fun x ↦ (hΨ₁d x).continuousAt
  let f₂ : ℝ → Fin 2 → ℂ := fun x ↦ (2 : ℂ) • (laxL1 *ᵥ Ψ₁ x)
  have hf₂ : Continuous f₂ := by
    simpa [f₂, Function.comp_def, Pi.smul_def, matCLM_apply] using
      Continuous.const_smul ((matCLM laxL1).continuous.comp hΨ₁_cont) (2 : ℂ)
  let v₂ : Fin 2 → ℂ := initVec2 useA (U 0 : ℂ) lam
  let Ψ₂ : ℝ → Fin 2 → ℂ := fun x ↦
    TauCeti.dysonSeriesLeft M x (v₂ + ∫ s in (0 : ℝ)..x, TauCeti.dysonSeries (-M) s (f₂ s))
  have hΨ₂0 : Ψ₂ 0 = v₂ := by
    simp [Ψ₂, TauCeti.dysonSeriesLeft_zero, intervalIntegral.integral_same]
  have hΨ₂d : ∀ x : ℝ, HasDerivAt Ψ₂ (laxL (U x : ℂ) lam *ᵥ Ψ₂ x + (2 : ℂ) • (laxL1 *ᵥ Ψ₁ x)) x :=
    fun x ↦ by
      simpa [M, Ψ₂, f₂, matCLM_apply] using
        TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hM hf₂ v₂ x
  let p₂ : ℝ → ℂ := fun x ↦ Ψ₂ x 0
  let q₂ : ℝ → ℂ := fun x ↦ Ψ₂ x 1
  have hpq₂ : ∀ x : ℝ, HasDerivAt p₂ (lam * p₂ x + (U x : ℂ) * q₂ x + 2 * p₁ x) x ∧
      HasDerivAt q₂ (-(U x : ℂ) * p₂ x - lam * q₂ x - 2 * q₁ x) x := fun x ↦ by
    have hc := hasDerivAt_components_of_lax_inhom hΨ₂d x
    exact ⟨by simpa [p₂, q₂, Ψ₁] using hc.1,
      by simpa [p₂, q₂, Ψ₁, sub_eq_add_neg] using hc.2⟩
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun x ↦
    travelingLaxA (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ)
      ((iteratedDeriv 2 U x : ℝ) : ℂ) lam
  let A₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun x ↦
    travelingLaxA1 (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ) lam
  let A₂ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun x ↦ travelingLaxA2 (U x : ℂ) lam
  have hΨ0_eq : Ψ 0 = initVec useA (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω lam := by
    ext i; fin_cases i <;> [exact hp0; exact hq0]
  have hΨ₁0_eq : Ψ₁ 0 = initVec1 useA (c : ℂ) (U 0 : ℂ) lam := by
    ext i; fin_cases i <;> [exact hp10; exact hq10]
  have hA₂_rel : ∀ x : ℝ, A x *ᵥ Ψ₂ x + (2 : ℂ) • (A₁ x *ᵥ Ψ₁ x) + A₂ x *ᵥ Ψ x = Ω • Ψ₂ x :=
    fun x ↦ by
      let w : ℝ → Fin 2 → ℂ := fun y ↦
        A y *ᵥ Ψ₂ y + (2 : ℂ) • (A₁ y *ᵥ Ψ₁ y) + A₂ y *ᵥ Ψ y - Ω • Ψ₂ y
      have hw0 : w 0 = 0 := by
        refine sub_eq_zero.mpr ?_
        rw [hΨ₂0, hΨ₁0_eq, hΨ0_eq]; simp only [A, A₁, A₂, hU'0, Complex.ofReal_zero]
        exact initVec2_relation_at0 useA h40 h50 hQ1 hQ2
      have hwd : ∀ y : ℝ, HasDerivAt w (laxL (U y : ℂ) lam *ᵥ w y) y := fun y ↦ by
        have hd1 := rev_hasDerivAt_matMulVec (rev_hasDerivAt_travelingLaxA_entry hprof lam y)
          (hΨ₂d y)
        have hd2 := (rev_hasDerivAt_matMulVec
          (hasDerivAt_travelingLaxA1_entry (c := c) hprof'.1 lam y)
          (hΨ₁d y)).const_smul (2 : ℂ)
        have hd3 := rev_hasDerivAt_matMulVec
          (hasDerivAt_travelingLaxA2_entry (c := c) hprof'.1 lam y) (hΨd y)
        have hd4 := (hΨ₂d y).const_smul Ω
        refine (((hd1.fun_add hd2).fun_add hd3).fun_sub hd4).congr_deriv ?_
        have hA₁Ψ : A y *ᵥ Ψ₁ y + A₁ y *ᵥ Ψ y = Ω • Ψ₁ y := hA₁_rel y
        have h2L₁ : (2 : ℂ) • (laxL1 *ᵥ (A y *ᵥ Ψ₁ y)) + (2 : ℂ) • (laxL1 *ᵥ (A₁ y *ᵥ Ψ y)) =
            (2 : ℂ) • (Ω • (laxL1 *ᵥ Ψ₁ y)) := by
          rw [← smul_add, ← Matrix.mulVec_add, hA₁Ψ, Matrix.mulVec_smul]
        simp only [w, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
          smul_add, smul_sub]
        ext i; have h2i := congr_fun h2L₁ i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2i ⊢
        linear_combination h2i
      exact sub_eq_zero.mp (eq_zero_of_laxODE_zero hprof'.1 hwd hw0 x)
  have hΨ_sh : ∀ x : ℝ, Ψ (x + L) = ρ • Ψ x := fun x ↦ by
    ext i; fin_cases i <;> [exact (hsh x).1; exact (hsh x).2]
  have hΨ₁_sh : ∀ x : ℝ, Ψ₁ (x + L) = ρ • Ψ₁ x + μ₁ • Ψ x := fun x ↦ by
    ext i; fin_cases i <;> [exact (hsh₁ x).1; exact (hsh₁ x).2]
  have hΨ0_ne : Ψ 0 ≠ 0 := initVec_vec_ne_zero hΩ hs0 h50 hP hp0 hq0
  have hΔ_eig : A 0 *ᵥ (Ψ₂ L - ρ • Ψ₂ 0 - (2 * μ₁) • Ψ₁ 0) =
      Ω • (Ψ₂ L - ρ • Ψ₂ 0 - (2 * μ₁) • Ψ₁ 0) := by
    have hperA : A L = A 0 := by simpa [A] using periodic_travelingLaxA hper hprof lam 0
    have hU0 : U L = U 0 := by simpa using hper 0
    have hU'L : deriv U L = deriv U 0 := by simpa using rev_periodic_deriv_of_periodic hper 0
    have hperA1 : A₁ L = A₁ 0 := by simp only [A₁, hU0, hU'L]
    have hperA2 : A₂ L = A₂ 0 := by simp only [A₂, hU0]
    have hL2 := hA₂_rel (0 + L)
    rw [hΨ_sh 0, hΨ₁_sh 0] at hL2
    simp only [zero_add] at hL2
    rw [hperA, hperA1, hperA2] at hL2
    have h02 := hA₂_rel 0
    have h01 := hA₁_rel 0
    ext i
    have hL2i := congr_fun hL2 i
    have h02i := congr_fun h02 i
    have h01i := congr_fun h01 i
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hL2i h02i h01i ⊢
    linear_combination hL2i - ρ * h02i - 2 * μ₁ * h01i
  obtain ⟨μ₂, hμ₂⟩ := exists_smul_of_traceless_eigenvector hΩ
    (trace_travelingLaxA (c : ℂ) (U 0 : ℂ) ((deriv U 0 : ℝ) : ℂ)
      ((iteratedDeriv 2 U 0 : ℝ) : ℂ) lam)
    hΨ0_ne (hsep'.2 0) hΔ_eig
  have hΨ₂_sh : ∀ x : ℝ, Ψ₂ (x + L) = ρ • Ψ₂ x + (2 * μ₁) • Ψ₁ x + μ₂ • Ψ x := fun x ↦ by
    let w : ℝ → Fin 2 → ℂ := fun y ↦ Ψ₂ (y + L) - ρ • Ψ₂ y - (2 * μ₁) • Ψ₁ y - μ₂ • Ψ y
    have hw0 : w 0 = 0 := by simp [w, hμ₂]
    have hwd : ∀ y : ℝ, HasDerivAt w (laxL (U y : ℂ) lam *ᵥ w y) y := fun y ↦ by
      have hd1 : HasDerivAt (fun z ↦ Ψ₂ (z + L))
          (laxL (U y : ℂ) lam *ᵥ Ψ₂ (y + L) + (2 : ℂ) • (laxL1 *ᵥ (ρ • Ψ₁ y + μ₁ • Ψ y))) y := by
        simpa [hper y, hΨ₁_sh y] using (hΨ₂d (y + L)).comp_add_const y L
      have hd2 := (hΨ₂d y).const_smul ρ
      have hd3 := (hΨ₁d y).const_smul (2 * μ₁)
      have hd4 := (hΨd y).const_smul μ₂
      refine (((hd1.fun_sub hd2).fun_sub hd3).fun_sub hd4).congr_deriv ?_
      ext i
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hz := eq_zero_of_laxODE_zero hprof'.1 hwd hw0 x
    ext i; have hzi := congr_fun hz i
    simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hzi ⊢
    linear_combination hzi
  have hpc3 := hsep'.1.contDiff_three hprof'.1
  have hp₁c3 : ContDiff ℝ 3 p₁ ∧ ContDiff ℝ 3 q₁ :=
    contDiff_three_of_hasDerivAt_lax_inhom hprof'.1 (hpc3.1.of_le (by norm_num))
      (hpc3.2.neg.of_le (by norm_num))
      (fun x ↦ (hpq₁ x).1) (fun x ↦ by simpa [sub_eq_add_neg] using (hpq₁ x).2)
  have hp₂c3 : ContDiff ℝ 3 p₂ ∧ ContDiff ℝ 3 q₂ :=
    contDiff_three_of_hasDerivAt_lax_inhom hprof'.1
      ((contDiff_const.mul hp₁c3.1).of_le (by norm_num))
      (((contDiff_const.mul hp₁c3.2).neg).of_le (by norm_num))
      (fun x ↦ (hpq₂ x).1) (fun x ↦ by simpa [sub_eq_add_neg] using (hpq₂ x).2)
  have hjet0 := hasDerivAt_lax_jet3_zero hprof'.1 hsep'.1
  have hjet1 := hasDerivAt_lax_jet3_one hprof'.1 hsep'.1 hpq₁
  have hjet2 := hasDerivAt_lax_inhom_jet3 hprof'.1
    (f := fun x ↦ 2 * p₁ x)
    (f1 := fun x ↦ 2 * (lam * p₁ x + (U x : ℂ) * q₁ x + p x))
    (f2 := fun x ↦ 2 * (lam * (lam * p₁ x + (U x : ℂ) * q₁ x + p x) +
      ((deriv U x : ℝ) : ℂ) * q₁ x +
      (U x : ℂ) * (-(U x : ℂ) * p₁ x - lam * q₁ x + -q x) +
      (lam * p x + (U x : ℂ) * q x + 0)))
    (g := fun x ↦ -(2 * q₁ x))
    (g1 := fun x ↦ -(2 * (-(U x : ℂ) * p₁ x - lam * q₁ x + -q x)))
    (g2 := fun x ↦ -(2 * (-((deriv U x : ℝ) : ℂ) * p₁ x -
      (U x : ℂ) * (lam * p₁ x + (U x : ℂ) * q₁ x + p x) -
      lam * (-(U x : ℂ) * p₁ x - lam * q₁ x + -q x) +
      -(-(U x : ℂ) * p x - lam * q x + 0))))
    (fun x ↦ (hpq₂ x).1) (fun x ↦ by simpa [sub_eq_add_neg] using (hpq₂ x).2)
    (fun x ↦ (hpq₁ x).1.const_mul 2) (fun x ↦ (hjet1.1 x).const_mul 2)
    (fun x ↦ ((by simpa [sub_eq_add_neg] using (hpq₁ x).2 : HasDerivAt q₁ _ x).const_mul 2).neg)
    (fun x ↦ ((hjet1.2.1 x).const_mul 2).neg)
  let u₂ : ℝ → ℂ := fun x ↦ 2 * (p x * p₂ x + p₁ x * p₁ x - q x * q₂ x - q₁ x * q₁ x)
  have hu₂_c3 : ContDiff ℝ 3 u₂ := contDiff_const.mul
    ((((hpc3.1.mul hp₂c3.1).add (hp₁c3.1.mul hp₁c3.1)).sub (hpc3.2.mul hp₂c3.2)).sub
      (hp₁c3.2.mul hp₁c3.2))
  have hu₂_stab : IsStabilityEigenfunction c U (2 * Ω) u₂ := by
    rw [isStabilityEigenfunction_iff]
    refine ⟨hu₂_c3, fun x ↦ ?_⟩
    have hd1 : deriv u₂ x =
        2 * ((lam * p x + (U x : ℂ) * q x) * p₂ x +
          p x * (lam * p₂ x + (U x : ℂ) * q₂ x + 2 * p₁ x) +
          2 * p₁ x * (lam * p₁ x + (U x : ℂ) * q₁ x + p x) -
          ((-(U x : ℂ) * p x - lam * q x) * q₂ x +
          q x * (-(U x : ℂ) * p₂ x - lam * q₂ x - 2 * q₁ x)) -
          2 * q₁ x * (-(U x : ℂ) * p₁ x - lam * q₁ x - q x)) := by
      have hd := ((((((hpq x).1.mul (hpq₂ x).1).fun_add ((hpq₁ x).1.mul (hpq₁ x).1)).fun_sub
        ((hpq x).2.mul (hpq₂ x).2)).fun_sub ((hpq₁ x).2.mul (hpq₁ x).2)).const_mul 2).deriv
      convert hd using 1; ring
    have hd3_pp2 := iteratedDeriv_three_mul
      (fun y ↦ by simpa using (hpq y).1) hjet0.1 hjet0.2.2.1
      (fun y ↦ (hpq₂ y).1) hjet2.1 hjet2.2.2.1 x
    have hd3_p1 := iteratedDeriv_three_mul
      (fun y ↦ (hpq₁ y).1) hjet1.1 hjet1.2.2.1 (fun y ↦ (hpq₁ y).1) hjet1.1 hjet1.2.2.1 x
    have hd3_qq2 := iteratedDeriv_three_mul
      (fun y ↦ by simpa using (hpq y).2) hjet0.2.1 hjet0.2.2.2
      (fun y ↦ by simpa [sub_eq_add_neg] using (hpq₂ y).2) hjet2.2.1 hjet2.2.2.2 x
    have hd3_q1 := iteratedDeriv_three_mul
      (fun y ↦ by simpa [sub_eq_add_neg] using (hpq₁ y).2) hjet1.2.1 hjet1.2.2.2
      (fun y ↦ by simpa [sub_eq_add_neg] using (hpq₁ y).2) hjet1.2.1 hjet1.2.2.2 x
    have hc_pp2 : ContDiffAt ℝ 3 (fun y ↦ p y * p₂ y) x := (hpc3.1.mul hp₂c3.1).contDiffAt
    have hc_p1 : ContDiffAt ℝ 3 (fun y ↦ p₁ y * p₁ y) x := (hp₁c3.1.mul hp₁c3.1).contDiffAt
    have hc_qq2 : ContDiffAt ℝ 3 (fun y ↦ q y * q₂ y) x := (hpc3.2.mul hp₂c3.2).contDiffAt
    have hc_q1 : ContDiffAt ℝ 3 (fun y ↦ q₁ y * q₁ y) x := (hp₁c3.2.mul hp₁c3.2).contDiffAt
    have hd3 : iteratedDeriv 3 u₂ x =
        2 * (iteratedDeriv 3 (fun y ↦ p y * p₂ y) x + iteratedDeriv 3 (fun y ↦ p₁ y * p₁ y) x -
          iteratedDeriv 3 (fun y ↦ q y * q₂ y) x - iteratedDeriv 3 (fun y ↦ q₁ y * q₁ y) x) := by
      dsimp only [u₂]
      rw [iteratedDeriv_const_mul_field,
        iteratedDeriv_fun_sub ((hc_pp2.add hc_p1).sub hc_qq2) hc_q1,
        iteratedDeriv_fun_sub (hc_pp2.add hc_p1) hc_qq2,
        iteratedDeriv_fun_add hc_pp2 hc_p1]
    have he0 := congr_fun (hsep'.2 x) 0
    have he1 := congr_fun (hsep'.2 x) 1
    have hf0 := congr_fun (hA₁_rel x) 0
    have hf1 := congr_fun (hA₁_rel x) 1
    have hg0 := congr_fun (hA₂_rel x) 0
    have hg1 := congr_fun (hA₂_rel x) 1
    simp only [A, A₁, A₂, Ψ, Ψ₁, Ψ₂, travelingLaxA1_apply_zero_zero, travelingLaxA1_apply_zero_one,
      travelingLaxA1_apply_one_zero, travelingLaxA1_apply_one_one, travelingLaxA2_apply_zero_zero,
      travelingLaxA2_apply_zero_one, travelingLaxA2_apply_one_zero, travelingLaxA2_apply_one_one,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, travelingLaxA_apply_zero_zero, travelingLaxA_apply_zero_one,
      travelingLaxA_apply_one_zero, travelingLaxA_apply_one_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at he0 he1 hf0 hf1 hg0 hg1
    rw [hd3, hd3_pp2, hd3_p1, hd3_qq2, hd3_q1, hd1]
    dsimp only [u₂, p₂, q₂]
    linear_combination -2 * Ψ₂ x 0 * he0 + 2 * Ψ₂ x 1 * he1 - 4 * p₁ x * hf0 + 4 * q₁ x * hf1 -
      2 * p x * hg0 + 2 * q x * hg1
  refine ⟨u₂, 2 * (ρ * μ₂ + μ₁ ^ 2), 4 * ρ * μ₁, -48 * lam,
    -8 * lam * (12 * lam ^ 2 + (2 * (U 0 : ℂ) ^ 2 - (c : ℂ))) +
      2 * scaleS0 useA (c : ℂ) (U 0 : ℂ) Ω lam,
    hu₂_stab, fun x ↦ ?_, ?_⟩
  · have hpx := (hsh x).1; have hqx := (hsh x).2
    have hp1x := (hsh₁ x).1; have hq1x := (hsh₁ x).2
    have hp2x : p₂ (x + L) = ρ * p₂ x + 2 * μ₁ * p₁ x + μ₂ * p x := by
      have h := congr_fun (hΨ₂_sh x) 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Ψ, Ψ₁, Matrix.cons_val_zero] at h
      exact h
    have hq2x : q₂ (x + L) = ρ * q₂ x + 2 * μ₁ * q₁ x + μ₂ * q x := by
      have h := congr_fun (hΨ₂_sh x) 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Ψ, Ψ₁, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h
      exact h
    simp only [u₂, squaredEigenfunction_apply, hpx, hqx, hp1x, hq1x, hp2x, hq2x]; ring
  · have hdu2 : deriv u₂ 0 =
        2 * ((lam * p 0 + (U 0 : ℂ) * q 0) * p₂ 0 +
          p 0 * (lam * p₂ 0 + (U 0 : ℂ) * q₂ 0 + 2 * p₁ 0) +
          2 * p₁ 0 * (lam * p₁ 0 + (U 0 : ℂ) * q₁ 0 + p 0) -
          ((-(U 0 : ℂ) * p 0 - lam * q 0) * q₂ 0 +
          q 0 * (-(U 0 : ℂ) * p₂ 0 - lam * q₂ 0 - 2 * q₁ 0)) -
          2 * q₁ 0 * (-(U 0 : ℂ) * p₁ 0 - lam * q₁ 0 - q 0)) := by
      have hd := ((((((hpq 0).1.mul (hpq₂ 0).1).fun_add ((hpq₁ 0).1.mul (hpq₁ 0).1)).fun_sub
        ((hpq 0).2.mul (hpq₂ 0).2)).fun_sub ((hpq₁ 0).2.mul (hpq₁ 0).2)).const_mul 2).deriv
      convert hd using 1; ring
    have hd2_pp2 := iteratedDeriv_two_mul
      (fun y ↦ by simpa using (hpq y).1) hjet0.1 (fun y ↦ (hpq₂ y).1) hjet2.1 0
    have hd2_p1 := iteratedDeriv_two_mul
      (fun y ↦ (hpq₁ y).1) hjet1.1 (fun y ↦ (hpq₁ y).1) hjet1.1 0
    have hd2_qq2 := iteratedDeriv_two_mul
      (fun y ↦ by simpa using (hpq y).2) hjet0.2.1
      (fun y ↦ by simpa [sub_eq_add_neg] using (hpq₂ y).2) hjet2.2.1 0
    have hd2_q1 := iteratedDeriv_two_mul
      (fun y ↦ by simpa [sub_eq_add_neg] using (hpq₁ y).2) hjet1.2.1
      (fun y ↦ by simpa [sub_eq_add_neg] using (hpq₁ y).2) hjet1.2.1 0
    have hc_pp2 : ContDiffAt ℝ 2 (fun y ↦ p y * p₂ y) 0 :=
      ((hpc3.1.mul hp₂c3.1).of_le (by norm_num)).contDiffAt
    have hc_p1 : ContDiffAt ℝ 2 (fun y ↦ p₁ y * p₁ y) 0 :=
      ((hp₁c3.1.mul hp₁c3.1).of_le (by norm_num)).contDiffAt
    have hc_qq2 : ContDiffAt ℝ 2 (fun y ↦ q y * q₂ y) 0 :=
      ((hpc3.2.mul hp₂c3.2).of_le (by norm_num)).contDiffAt
    have hc_q1 : ContDiffAt ℝ 2 (fun y ↦ q₁ y * q₁ y) 0 :=
      ((hp₁c3.2.mul hp₁c3.2).of_le (by norm_num)).contDiffAt
    have hd2u2 : iteratedDeriv 2 u₂ 0 =
        2 * (iteratedDeriv 2 (fun y ↦ p y * p₂ y) 0 + iteratedDeriv 2 (fun y ↦ p₁ y * p₁ y) 0 -
          iteratedDeriv 2 (fun y ↦ q y * q₂ y) 0 - iteratedDeriv 2 (fun y ↦ q₁ y * q₁ y) 0) := by
      dsimp only [u₂]
      rw [iteratedDeriv_const_mul_field,
        iteratedDeriv_fun_sub ((hc_pp2.add hc_p1).sub hc_qq2) hc_q1,
        iteratedDeriv_fun_sub (hc_pp2.add hc_p1) hc_qq2,
        iteratedDeriv_fun_add hc_pp2 hc_p1]
    have hp20 : p₂ 0 = v₂ 0 := congr_fun hΨ₂0 0
    have hq20 : q₂ 0 = v₂ 1 := congr_fun hΨ₂0 1
    rw [charPolyP_apply] at hP
    cases useA
    · refine fin3_ext ?_ ?_ ?_ <;>
        simp only [u₂, hdu2, hd2u2, hd2_pp2, hd2_p1, hd2_qq2, hd2_q1, hp0, hq0, hp10, hq10, hp20,
          hq20, v₂, hU'0, Complex.ofReal_zero, initVec_false_zero, initVec_false_one,
          initVec1_false_zero, initVec1_false_one, initVec2_false_zero, initVec2_false_one,
          scaleS0_false, basisV_zero, basisV_one, basisV_two, basisV1_zero, basisV1_one,
          basisV1_two, basisV2_zero, basisV2_one, basisV2_two, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · linear_combination 8 * h50 + 2 * hQ1 + 4 * lam ^ 2 * hQ2
      · linear_combination -48 * lam * h50 - 12 * lam * hQ1 - 8 * lam ^ 3 * hQ2
      · linear_combination 32 * (lam ^ 2 - (U 0 : ℂ) ^ 2) * h50 +
          8 * (lam ^ 2 - (U 0 : ℂ) ^ 2) * hQ1 +
          16 * lam ^ 2 * (lam ^ 2 - (U 0 : ℂ) ^ 2) * hQ2 +
          128 * lam ^ 2 * h50 + 32 * lam ^ 2 * hQ1 + 32 * lam ^ 2 * h50 + 8 * hP
    · refine fin3_ext ?_ ?_ ?_ <;>
        simp only [u₂, hdu2, hd2u2, hd2_pp2, hd2_p1, hd2_qq2, hd2_q1, hp0, hq0, hp10, hq10, hp20,
          hq20, v₂, hU'0, Complex.ofReal_zero, initVec_true_zero, initVec_true_one,
          initVec1_true_zero, initVec1_true_one, initVec2_true_zero, initVec2_true_one,
          scaleS0_true, basisV_zero, basisV_one, basisV_two, basisV1_zero, basisV1_one,
          basisV1_two, basisV2_zero, basisV2_one, basisV2_two, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · linear_combination -8 * h50 - 2 * hQ1 - 4 * lam ^ 2 * hQ2
      · linear_combination -48 * lam * h50 - 12 * lam * hQ1 - 8 * lam ^ 3 * hQ2
      · linear_combination -32 * (lam ^ 2 - (U 0 : ℂ) ^ 2) * h50 -
          8 * (lam ^ 2 - (U 0 : ℂ) ^ 2) * hQ1 -
          16 * lam ^ 2 * (lam ^ 2 - (U 0 : ℂ) ^ 2) * hQ2 -
          128 * lam ^ 2 * h50 - 32 * lam ^ 2 * hQ1 - 32 * lam ^ 2 * h50 - 8 * hP

/-! ### 3. Main Reverse Spectral Inclusion and Equivalence Theorems -/

private lemma norm_sq_ne_one_of_norm_ne_one {ρ : ℂ} (h : ‖ρ‖ ≠ 1) : ‖ρ ^ 2‖ ≠ 1 := by
  intro hsq
  rw [norm_pow] at hsq
  have hn : 0 ≤ ‖ρ‖ := norm_nonneg ρ
  have h1 : (‖ρ‖ - 1) * (‖ρ‖ + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp h1 with hm | hp
  · exact h (sub_eq_zero.mp hm)
  · linarith

/-- Reverse spectral inclusion for unstable eigenvalues: for a smooth, even, `L`-periodic
traveling-wave profile `U` of the focusing mKdV equation, every eigenvalue
`Λ ∈ stabilitySpectrum c U` with `Λ.re ≠ 0` satisfies `Λ^2 = 4 P(λ)` for some
`λ ∈ laxSpectrum U`. -/
theorem exists_mem_laxSpectrum_sq_eq_four_mul_charPolyP_of_mem_stabilitySpectrum
    {c b d L : ℝ} {U : ℝ → ℝ} (hL : 0 < L) (hper : Function.Periodic U L)
    (heven : ∀ x : ℝ, U (-x) = U x) (hprof : IsTravelingProfile2 c b U)
    (hinv : IsFirstOrderInvariant c b d U) {Λ : ℂ}
    (hΛ : Λ ∈ stabilitySpectrum c U) (hre : Λ.re ≠ 0) :
    ∃ lam ∈ laxSpectrum U, Λ ^ 2 = 4 * charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam := by
  by_contra hno
  push Not at hno
  set Ω : ℂ := Λ / 2
  have h2Ω : 2 * Ω = Λ := by dsimp only [Ω]; ring
  have hΩre : Ω.re ≠ 0 := by
    intro h0; apply hre
    have h := congr_arg Complex.re h2Ω
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, h0,
      mul_zero] at h
    exact h.symm
  have hΩ : Ω ≠ 0 := fun h0 ↦ hΩre (by rw [h0]; simp)
  have hnot_of_P : ∀ lam : ℂ, charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam = Ω ^ 2 →
      lam ∉ laxSpectrum U := fun lam hP hmem ↦
    hno lam hmem (by rw [← h2Ω, hP]; ring)
  rw [mem_stabilitySpectrum_iff_bounded] at hΛ
  rcases hΛ with ⟨u, ⟨x₀, hx₀⟩, hbdd, hu_stab⟩
  rw [← h2Ω] at hu_stab
  have hprof' := (isTravelingProfile2_iff c b U).mp hprof
  have hcontra_basis :
      ∀ {u₀ u₁ u₂ : ℝ → ℂ} {σ₀ σ₁ σ₂ a₁₀ a₂₀ a₂₁ : ℂ},
        IsStabilityEigenfunction c U (2 * Ω) u₀ →
        IsStabilityEigenfunction c U (2 * Ω) u₁ →
        IsStabilityEigenfunction c U (2 * Ω) u₂ →
        (wronskianAt0 u₀ u₁ u₂).det ≠ 0 →
        (∀ x, u₀ (x + L) = σ₀ * u₀ x) →
        (∀ x, u₁ (x + L) = a₁₀ * u₀ x + σ₁ * u₁ x) →
        (∀ x, u₂ (x + L) = a₂₀ * u₀ x + a₂₁ * u₁ x + σ₂ * u₂ x) →
        σ₀ ≠ 0 → σ₁ ≠ 0 → σ₂ ≠ 0 → ‖σ₀‖ ≠ 1 → ‖σ₁‖ ≠ 1 → ‖σ₂‖ ≠ 1 → False := by
    intro u₀ u₁ u₂ σ₀ σ₁ σ₂ a₁₀ a₂₀ a₂₁ h0 h1 h2 hdet hsh0 hsh1 hsh2
      hσ0 hσ1 hσ2 hn0 hn1 hn2
    obtain ⟨α, hαeq⟩ := exists_linear_comb_of_wronskian_det_ne_zero hprof'.1 h0 h1 h2 hu_stab hdet
    have hα : α ≠ 0 := fun h0' ↦ hx₀ (by rw [hαeq, h0']; simp)
    have hli := linearIndependent_of_wronskian_det_ne_zero
      (((isStabilityEigenfunction_iff ..).mp h0).1.of_le (by norm_num))
      (((isStabilityEigenfunction_iff ..).mp h1).1.of_le (by norm_num))
      (((isStabilityEigenfunction_iff ..).mp h2).1.of_le (by norm_num)) hdet
    have hnb := not_isBoundedScalar_of_upperTriangular_shift hli hsh0 hsh1 hsh2
      hσ0 hσ1 hσ2 hn0 hn1 hn2 hα
    exact hnb (hαeq ▸ hbdd)
  obtain ⟨z₁, z₂, z₃, hv1, hv2, hv3⟩ := exists_cubic_roots_charPolyP (c : ℂ) (d : ℂ) (b : ℂ) Ω
  have hprod_ne : z₁ * z₂ * z₃ ≠ 0 := fun h0 ↦
    b_sq_add_omega_sq_ne_zero b hΩre (by linear_combination -hv3 + 16 * h0)
  have hz1_ne : z₁ ≠ 0 := fun h ↦ hprod_ne (by simp [h])
  have hz2_ne : z₂ ≠ 0 := fun h ↦ hprod_ne (by simp [h])
  have hz3_ne : z₃ ≠ 0 := fun h ↦ hprod_ne (by simp [h])
  have hP_of_vieta : ∀ {w₁ w₂ w₃ lam : ℂ},
      16 * (w₁ + w₂ + w₃) = 8 * (c : ℂ) →
      16 * (w₁ * w₂ + w₁ * w₃ + w₂ * w₃) = (c : ℂ) ^ 2 + 4 * (d : ℂ) →
      16 * (w₁ * w₂ * w₃) = (b : ℂ) ^ 2 + Ω ^ 2 →
      lam ^ 2 = w₁ → charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam = Ω ^ 2 := by
    intro w₁ w₂ w₃ lam h1 h2 h3 hl
    rw [charPolyP_apply]
    have h4 : lam ^ 4 = w₁ ^ 2 := by rw [show lam ^ 4 = (lam ^ 2) ^ 2 by ring, hl]
    have h6 : lam ^ 6 = w₁ ^ 3 := by rw [show lam ^ 6 = (lam ^ 2) ^ 3 by ring, hl]
    rw [h6, h4, hl]
    linear_combination w₁ ^ 2 * h1 - w₁ * h2 + h3
  have handle_double : ∀ {w₁ w₃ : ℂ}, w₁ ≠ 0 → w₃ ≠ w₁ →
      16 * (2 * w₁ + w₃) = 8 * (c : ℂ) →
      16 * (w₁ ^ 2 + 2 * w₁ * w₃) = (c : ℂ) ^ 2 + 4 * (d : ℂ) →
      16 * (w₁ ^ 2 * w₃) = (b : ℂ) ^ 2 + Ω ^ 2 → False := by
    intro w₁ w₃ hw1 hne h1 h2 h3
    obtain ⟨lam₁, hl1⟩ := IsAlgClosed.exists_pow_nat_eq w₁ (by norm_num : 0 < 2)
    obtain ⟨lam₃, hl3⟩ := IsAlgClosed.exists_pow_nat_eq w₃ (by norm_num : 0 < 2)
    have hlam1_ne : lam₁ ≠ 0 := fun h ↦ hw1 (by rw [← hl1, h]; norm_num)
    have hP1 : charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam₁ = Ω ^ 2 :=
      hP_of_vieta (w₂ := w₁) (w₃ := w₃) (by linear_combination h1) (by linear_combination h2)
        (by linear_combination h3) hl1
    have hP3 : charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam₃ = Ω ^ 2 :=
      hP_of_vieta (w₁ := w₃) (w₂ := w₁) (w₃ := w₁) (by linear_combination h1)
        (by linear_combination h2) (by linear_combination h3) hl3
    have hQ1 : 48 * lam₁ ^ 4 - 16 * (c : ℂ) * lam₁ ^ 2 + ((c : ℂ) ^ 2 + 4 * (d : ℂ)) = 0 := by
      have h4 : lam₁ ^ 4 = w₁ ^ 2 := by rw [show lam₁ ^ 4 = (lam₁ ^ 2) ^ 2 by ring, hl1]
      rw [h4, hl1]; linear_combination 2 * w₁ * h1 - h2
    obtain ⟨useA₁, p₁, q₁, ρ₁, hs1, hp10, hq10, hsep1, hρ1_ne, hρ1_n, hsh1, hst0, hu0_sh,
      hjet0⟩ := build_lax_root0 hL hper heven hprof hinv hΩ hP1 (hnot_of_P lam₁ hP1)
    obtain ⟨p₁', q₁', μ₁, _, _, _, _, _, hst1, hu1_sh, a, hjet1⟩ :=
      build_lax_root1 hper heven hprof hinv useA₁ hΩ hs1 hP1 hQ1 hp10 hq10 hsep1 hsh1
    obtain ⟨useA₃, p₃, q₃, ρ₃, hs3, _, _, _, hρ3_ne, hρ3_n, _, hst2, hu2_sh, hjet2⟩ :=
      build_lax_root0 hL hper heven hprof hinv hΩ hP3 (hnot_of_P lam₃ hP3)
    have hW : wronskianAt0 (squaredEigenfunction p₁ q₁)
        (fun x ↦ 2 * (p₁ x * p₁' x - q₁ x * q₁' x)) (squaredEigenfunction p₃ q₃) =
        Matrix.of (fun i j : Fin 3 ↦
          ![scaleS0 useA₁ (c : ℂ) (U 0 : ℂ) Ω lam₁ • basisV (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω w₁,
            a • basisV (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω w₁ +
              (2 * lam₁ * scaleS0 useA₁ (c : ℂ) (U 0 : ℂ) Ω lam₁) •
                basisV1 (c : ℂ) (U 0 : ℂ) Ω w₁,
            scaleS0 useA₃ (c : ℂ) (U 0 : ℂ) Ω lam₃ •
              basisV (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω w₃] j i) :=
      wronskianAt0_eq_of_jets (by rw [← hl1]; exact hjet0) (by rw [← hl1]; exact hjet1)
        (by rw [← hl3]; exact hjet2)
    have hdet : (wronskianAt0 (squaredEigenfunction p₁ q₁)
        (fun x ↦ 2 * (p₁ x * p₁' x - q₁ x * q₁' x)) (squaredEigenfunction p₃ q₃)).det ≠ 0 := by
      rw [hW, det_basisV_double]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs1)
        (mul_ne_zero (mul_ne_zero two_ne_zero hlam1_ne) hs1)) hs3) (pow_ne_zero 2 hΩ))
        (pow_ne_zero 2 (sub_ne_zero.mpr hne))
    exact hcontra_basis (a₂₀ := 0) (a₂₁ := 0) hst0 hst1 hst2 hdet hu0_sh hu1_sh
      (fun x ↦ by rw [hu2_sh x]; ring) (pow_ne_zero 2 hρ1_ne) (pow_ne_zero 2 hρ1_ne)
      (pow_ne_zero 2 hρ3_ne) (norm_sq_ne_one_of_norm_ne_one hρ1_n)
      (norm_sq_ne_one_of_norm_ne_one hρ1_n) (norm_sq_ne_one_of_norm_ne_one hρ3_n)
  by_cases h12 : z₁ = z₂
  · by_cases h13 : z₁ = z₃
    · obtain ⟨lam₁, hl1⟩ := IsAlgClosed.exists_pow_nat_eq z₁ (by norm_num : 0 < 2)
      have hlam1_ne : lam₁ ≠ 0 := fun h ↦ hz1_ne (by rw [← hl1, h]; norm_num)
      have hP1 : charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam₁ = Ω ^ 2 := hP_of_vieta hv1 hv2 hv3 hl1
      have hQ1 : 48 * lam₁ ^ 4 - 16 * (c : ℂ) * lam₁ ^ 2 + ((c : ℂ) ^ 2 + 4 * (d : ℂ)) = 0 := by
        have h4 : lam₁ ^ 4 = z₁ ^ 2 := by rw [show lam₁ ^ 4 = (lam₁ ^ 2) ^ 2 by ring, hl1]
        rw [h4, hl1]; rw [← h12, ← h13] at hv1 hv2; linear_combination 2 * z₁ * hv1 - hv2
      have hQ2 : 96 * lam₁ ^ 2 - 16 * (c : ℂ) = 0 := by
        rw [hl1]; rw [← h12, ← h13] at hv1; linear_combination 2 * hv1
      obtain ⟨useA₁, p₁, q₁, ρ₁, hs1, hp10, hq10, hsep1, hρ1_ne, hρ1_n, hsh1, hst0, hu0_sh,
        hjet0⟩ := build_lax_root0 hL hper heven hprof hinv hΩ hP1 (hnot_of_P lam₁ hP1)
      obtain ⟨p₁', q₁', μ₁, hp1'0, hq1'0, hpq1', hA1', hsh1', hst1, hu1_sh, a, hjet1⟩ :=
        build_lax_root1 hper heven hprof hinv useA₁ hΩ hs1 hP1 hQ1 hp10 hq10 hsep1 hsh1
      obtain ⟨u₂, a₂₀, a₂₁, f, g, hst2, hu2_sh, hjet2⟩ :=
        build_lax_root2 hper heven hprof hinv useA₁ hΩ hs1 hP1 hQ1 hQ2 hp10 hq10 hp1'0 hq1'0
          hsep1 hpq1' hA1' hsh1 hsh1'
      have hW : wronskianAt0 (squaredEigenfunction p₁ q₁)
          (fun x ↦ 2 * (p₁ x * p₁' x - q₁ x * q₁' x)) u₂ =
          Matrix.of (fun i j : Fin 3 ↦
            ![scaleS0 useA₁ (c : ℂ) (U 0 : ℂ) Ω lam₁ • basisV (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω z₁,
              a • basisV (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω z₁ +
                (2 * lam₁ * scaleS0 useA₁ (c : ℂ) (U 0 : ℂ) Ω lam₁) •
                  basisV1 (c : ℂ) (U 0 : ℂ) Ω z₁,
              f • basisV (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω z₁ +
                g • basisV1 (c : ℂ) (U 0 : ℂ) Ω z₁ +
                (4 * z₁ * scaleS0 useA₁ (c : ℂ) (U 0 : ℂ) Ω lam₁) • basisV2] j i) :=
        wronskianAt0_eq_of_jets (by rw [← hl1]; exact hjet0) (by rw [← hl1]; exact hjet1)
          (by rw [← hl1]; exact hjet2)
      have hdet : (wronskianAt0 (squaredEigenfunction p₁ q₁)
          (fun x ↦ 2 * (p₁ x * p₁' x - q₁ x * q₁' x)) u₂).det ≠ 0 := by
        rw [hW, det_basisV_triple]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs1)
          (mul_ne_zero (mul_ne_zero two_ne_zero hlam1_ne) hs1))
          (mul_ne_zero (mul_ne_zero (by norm_num) hz1_ne) hs1))
          (pow_ne_zero 2 hΩ)
      exact hcontra_basis hst0 hst1 hst2 hdet hu0_sh hu1_sh hu2_sh
        (pow_ne_zero 2 hρ1_ne) (pow_ne_zero 2 hρ1_ne) (pow_ne_zero 2 hρ1_ne)
        (norm_sq_ne_one_of_norm_ne_one hρ1_n) (norm_sq_ne_one_of_norm_ne_one hρ1_n)
        (norm_sq_ne_one_of_norm_ne_one hρ1_n)
    · rw [← h12] at hv1 hv2 hv3
      exact handle_double hz1_ne (Ne.symm h13) (by linear_combination hv1)
        (by linear_combination hv2) (by linear_combination hv3)
  · by_cases h13 : z₁ = z₃
    · rw [← h13] at hv1 hv2 hv3
      exact handle_double hz1_ne (Ne.symm h12) (by linear_combination hv1)
        (by linear_combination hv2) (by linear_combination hv3)
    · by_cases h23 : z₂ = z₃
      · rw [← h23] at hv1 hv2 hv3
        exact handle_double hz2_ne h12 (by linear_combination hv1)
          (by linear_combination hv2) (by linear_combination hv3)
      · obtain ⟨lam₁, hl1⟩ := IsAlgClosed.exists_pow_nat_eq z₁ (by norm_num : 0 < 2)
        obtain ⟨lam₂, hl2⟩ := IsAlgClosed.exists_pow_nat_eq z₂ (by norm_num : 0 < 2)
        obtain ⟨lam₃, hl3⟩ := IsAlgClosed.exists_pow_nat_eq z₃ (by norm_num : 0 < 2)
        have hP1 : charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam₁ = Ω ^ 2 := hP_of_vieta hv1 hv2 hv3 hl1
        have hP2 : charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam₂ = Ω ^ 2 :=
          hP_of_vieta (w₁ := z₂) (w₂ := z₁) (w₃ := z₃) (by linear_combination hv1)
            (by linear_combination hv2) (by linear_combination hv3) hl2
        have hP3 : charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam₃ = Ω ^ 2 :=
          hP_of_vieta (w₁ := z₃) (w₂ := z₁) (w₃ := z₂) (by linear_combination hv1)
            (by linear_combination hv2) (by linear_combination hv3) hl3
        obtain ⟨useA₁, p₁, q₁, ρ₁, hs1, _, _, _, hρ1_ne, hρ1_n, _, hst0, hu0_sh, hjet0⟩ :=
          build_lax_root0 hL hper heven hprof hinv hΩ hP1 (hnot_of_P lam₁ hP1)
        obtain ⟨useA₂, p₂, q₂, ρ₂, hs2, _, _, _, hρ2_ne, hρ2_n, _, hst1, hu1_sh, hjet1⟩ :=
          build_lax_root0 hL hper heven hprof hinv hΩ hP2 (hnot_of_P lam₂ hP2)
        obtain ⟨useA₃, p₃, q₃, ρ₃, hs3, _, _, _, hρ3_ne, hρ3_n, _, hst2, hu2_sh, hjet2⟩ :=
          build_lax_root0 hL hper heven hprof hinv hΩ hP3 (hnot_of_P lam₃ hP3)
        have hW : wronskianAt0 (squaredEigenfunction p₁ q₁) (squaredEigenfunction p₂ q₂)
            (squaredEigenfunction p₃ q₃) =
            Matrix.of (fun i j : Fin 3 ↦
              ![scaleS0 useA₁ (c : ℂ) (U 0 : ℂ) Ω lam₁ • basisV (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω z₁,
                scaleS0 useA₂ (c : ℂ) (U 0 : ℂ) Ω lam₂ • basisV (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω z₂,
                scaleS0 useA₃ (c : ℂ) (U 0 : ℂ) Ω lam₃ •
                  basisV (c : ℂ) (b : ℂ) (U 0 : ℂ) Ω z₃] j i) :=
          wronskianAt0_eq_of_jets (by rw [← hl1]; exact hjet0) (by rw [← hl2]; exact hjet1)
            (by rw [← hl3]; exact hjet2)
        have hdet : (wronskianAt0 (squaredEigenfunction p₁ q₁) (squaredEigenfunction p₂ q₂)
            (squaredEigenfunction p₃ q₃)).det ≠ 0 := by
          rw [hW, det_basisV_distinct]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (mul_ne_zero (by norm_num) hs1) hs2) hs3) (pow_ne_zero 2 hΩ))
            (sub_ne_zero.mpr (Ne.symm h12))) (sub_ne_zero.mpr (Ne.symm h13)))
            (sub_ne_zero.mpr (Ne.symm h23))
        exact hcontra_basis (a₁₀ := 0) (a₂₀ := 0) (a₂₁ := 0) hst0 hst1 hst2 hdet hu0_sh
          (fun x ↦ by rw [hu1_sh x]; ring) (fun x ↦ by rw [hu2_sh x]; ring)
          (pow_ne_zero 2 hρ1_ne) (pow_ne_zero 2 hρ2_ne) (pow_ne_zero 2 hρ3_ne)
          (norm_sq_ne_one_of_norm_ne_one hρ1_n) (norm_sq_ne_one_of_norm_ne_one hρ2_n)
          (norm_sq_ne_one_of_norm_ne_one hρ3_n)

/-- Reverse spectral inclusion off the imaginary axis: every `Λ ∈ stabilitySpectrum c U` with
`Λ ∉ imaginaryAxis` belongs to `stabilitySpectrumOf c d b (laxSpectrum U)`. -/
theorem mem_stabilitySpectrumOf_of_mem_stabilitySpectrum_of_not_mem_imaginaryAxis
    {c b d L : ℝ} {U : ℝ → ℝ} (hL : 0 < L) (hper : Function.Periodic U L)
    (heven : ∀ x : ℝ, U (-x) = U x) (hprof : IsTravelingProfile2 c b U)
    (hinv : IsFirstOrderInvariant c b d U) {Λ : ℂ}
    (hΛ : Λ ∈ stabilitySpectrum c U) (him : Λ ∉ imaginaryAxis) :
    Λ ∈ stabilitySpectrumOf c d b (laxSpectrum U) := by
  rw [mem_imaginaryAxis_iff] at him
  rw [mem_stabilitySpectrumOf_iff]
  exact exists_mem_laxSpectrum_sq_eq_four_mul_charPolyP_of_mem_stabilitySpectrum
    hL hper heven hprof hinv hΛ him

/-- Spectral stability equivalence: for a non-constant, smooth, even, `L`-periodic traveling-wave
profile `U`, `stabilitySpectrum c U ⊆ imaginaryAxis` iff
`stabilitySpectrumOf c d b (laxSpectrum U) ⊆ imaginaryAxis`. -/
theorem stabilitySpectrum_subset_imaginaryAxis_iff
    {c b d L : ℝ} {U : ℝ → ℝ} (hL : 0 < L) (hper : Function.Periodic U L)
    (heven : ∀ x : ℝ, U (-x) = U x) (hprof : IsTravelingProfile2 c b U)
    (hinv : IsFirstOrderInvariant c b d U) (hnc : ∃ x₁ x₂ : ℝ, U x₁ ≠ U x₂) :
    stabilitySpectrum c U ⊆ imaginaryAxis ↔
      stabilitySpectrumOf c d b (laxSpectrum U) ⊆ imaginaryAxis := by
  refine ⟨fun hsub ↦
    (stabilitySpectrumOf_subset_stabilitySpectrum hL hper heven hprof hinv hnc).trans hsub,
    fun hsub Λ hΛ ↦ ?_⟩
  by_contra him
  exact him (hsub
    (mem_stabilitySpectrumOf_of_mem_stabilitySpectrum_of_not_mem_imaginaryAxis
      hL hper heven hprof hinv hΛ him))

/-- Spectral instability equivalence: for a non-constant, smooth, even, `L`-periodic
traveling-wave profile `U`, `stabilitySpectrum c U` contains an unstable eigenvalue off
`imaginaryAxis` iff `stabilitySpectrumOf c d b (laxSpectrum U)` does. -/
theorem exists_not_mem_imaginaryAxis_stabilitySpectrum_iff
    {c b d L : ℝ} {U : ℝ → ℝ} (hL : 0 < L) (hper : Function.Periodic U L)
    (heven : ∀ x : ℝ, U (-x) = U x) (hprof : IsTravelingProfile2 c b U)
    (hinv : IsFirstOrderInvariant c b d U) (hnc : ∃ x₁ x₂ : ℝ, U x₁ ≠ U x₂) :
    (∃ Λ ∈ stabilitySpectrum c U, Λ ∉ imaginaryAxis) ↔
      (∃ Λ ∈ stabilitySpectrumOf c d b (laxSpectrum U), Λ ∉ imaginaryAxis) :=
  ⟨fun ⟨Λ, hΛ, him⟩ ↦
    ⟨Λ, mem_stabilitySpectrumOf_of_mem_stabilitySpectrum_of_not_mem_imaginaryAxis
      hL hper heven hprof hinv hΛ him, him⟩,
   fun ⟨Λ, hΛ, him⟩ ↦
    ⟨Λ, stabilitySpectrumOf_subset_stabilitySpectrum hL hper heven hprof hinv hnc hΛ, him⟩⟩

/-- Full spectral equality when the algebraic image `stabilitySpectrumOf c d b (laxSpectrum U)`
contains the imaginary axis. -/
theorem stabilitySpectrum_eq_stabilitySpectrumOf_of_imaginaryAxis_subset
    {c b d L : ℝ} {U : ℝ → ℝ} (hL : 0 < L) (hper : Function.Periodic U L)
    (heven : ∀ x : ℝ, U (-x) = U x) (hprof : IsTravelingProfile2 c b U)
    (hinv : IsFirstOrderInvariant c b d U) (hnc : ∃ x₁ x₂ : ℝ, U x₁ ≠ U x₂)
    (him : imaginaryAxis ⊆ stabilitySpectrumOf c d b (laxSpectrum U)) :
    stabilitySpectrum c U = stabilitySpectrumOf c d b (laxSpectrum U) := by
  refine Set.Subset.antisymm (fun Λ hΛ ↦ ?_)
    (stabilitySpectrumOf_subset_stabilitySpectrum hL hper heven hprof hinv hnc)
  by_cases h : Λ ∈ imaginaryAxis
  · exact him h
  · exact mem_stabilitySpectrumOf_of_mem_stabilitySpectrum_of_not_mem_imaginaryAxis
      hL hper heven hprof hinv hΛ h

end Papers.arxiv_2501_15621
