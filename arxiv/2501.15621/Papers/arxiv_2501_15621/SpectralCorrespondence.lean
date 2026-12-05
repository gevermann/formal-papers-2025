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

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
# Spectral Correspondence between AKNS Lax and Linearized mKdV Stability Spectra

This module formalizes the full spectral correspondence of Section 3 of Cui and Pelinovsky
(`arXiv:2501.15621v1`) for smooth, even, periodic traveling-wave profiles `U` of the focusing
modified Korteweg-de Vries equation, proved under standard Lean axioms.

## Source correspondence

* `MKDVstabilityPerWave.tex` (`arXiv:2501.15621v1`):
  - `\label{eig_1}`, `\label{Lambda}` (Section 3):
    `imaginaryAxis`, `stabilitySpectrumOf`, `sq_mem_imaginaryAxis_iff`,
    `mem_imaginaryAxis_of_sq_eq_four_mul_charPolyP`,
    `stabilitySpectrumOf_subset_imaginaryAxis_iff`,
    `IsLaxODESolution.mulVec_travelingLaxA`,
    `stabilitySpectrumOf_subset_stabilitySpectrum`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_15621

open Matrix

/-! ### 1. Imaginary Axis and Spectral-Map Image -/

/-- The imaginary axis `{z : ℂ | z.re = 0}` in the complex plane. -/
def imaginaryAxis : Set ℂ := {z : ℂ | z.re = 0}

lemma imaginaryAxis_def : imaginaryAxis = {z : ℂ | z.re = 0} := by rfl

@[simp, grind =]
lemma mem_imaginaryAxis_iff (z : ℂ) : z ∈ imaginaryAxis ↔ z.re = 0 := by rfl

/-- Image of a Lax-spectral subset `S ⊆ ℂ` under the algebraic spectral relation
`Λ^2 = 4 P(λ)` for the traveling-wave parameters `(c, d, b)`. -/
def stabilitySpectrumOf (c d b : ℝ) (S : Set ℂ) : Set ℂ :=
  {Λ : ℂ | ∃ lam ∈ S, Λ ^ 2 = 4 * charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam}

lemma stabilitySpectrumOf_def (c d b : ℝ) (S : Set ℂ) :
    stabilitySpectrumOf c d b S =
      {Λ : ℂ | ∃ lam ∈ S, Λ ^ 2 = 4 * charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam} := by rfl

@[simp, grind =]
lemma mem_stabilitySpectrumOf_iff (c d b : ℝ) (S : Set ℂ) (Λ : ℂ) :
    Λ ∈ stabilitySpectrumOf c d b S ↔
      ∃ lam ∈ S, Λ ^ 2 = 4 * charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam := by rfl

/-- Monotonicity of `stabilitySpectrumOf c d b` with respect to subset inclusion. -/
theorem stabilitySpectrumOf_mono {c d b : ℝ} {S₁ S₂ : Set ℂ} (h : S₁ ⊆ S₂) :
    stabilitySpectrumOf c d b S₁ ⊆ stabilitySpectrumOf c d b S₂ := fun _ ⟨lam, hlam, hsq⟩ ↦
  ⟨lam, h hlam, hsq⟩

/-- Sign symmetry of the spectral-map image `stabilitySpectrumOf c d b S`. -/
theorem neg_mem_stabilitySpectrumOf_iff (c d b : ℝ) (S : Set ℂ) (Λ : ℂ) :
    -Λ ∈ stabilitySpectrumOf c d b S ↔ Λ ∈ stabilitySpectrumOf c d b S := by
  simp only [mem_stabilitySpectrumOf_iff, neg_sq]

/-- A complex number `z` lies on the imaginary axis iff `z^2` is real and nonpositive. -/
theorem sq_mem_imaginaryAxis_iff {z w : ℂ} (h : z ^ 2 = w) :
    z ∈ imaginaryAxis ↔ w.im = 0 ∧ w.re ≤ 0 := by
  have hre : w.re = z.re ^ 2 - z.im ^ 2 := by rw [← h, sq, Complex.mul_re]; ring
  have him : w.im = 2 * z.re * z.im := by rw [← h, sq, Complex.mul_im]; ring
  rw [mem_imaginaryAxis_iff, hre, him]
  refine ⟨fun hz ↦ by rw [hz]; exact ⟨by ring, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  rcases mul_eq_zero.mp (show z.re * z.im = 0 by linarith) with hzr | hzi
  · exact hzr
  · rw [hzi] at h2; nlinarith

/-- Under `Λ^2 = 4 P(λ)`, `Λ` lies on the imaginary axis iff `P(λ)` is real and nonpositive. -/
theorem mem_imaginaryAxis_of_sq_eq_four_mul_charPolyP {c d b : ℝ} {lam Λ : ℂ}
    (h : Λ ^ 2 = 4 * charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam) :
    Λ ∈ imaginaryAxis ↔
      (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).im = 0 ∧
        (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).re ≤ 0 := by
  rw [sq_mem_imaginaryAxis_iff h]
  simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
    Complex.mul_re, sub_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- The image `stabilitySpectrumOf c d b S` lies on the imaginary axis iff `P(λ) ∈ (-∞, 0]` for
every `λ ∈ S`. -/
theorem stabilitySpectrumOf_subset_imaginaryAxis_iff (c d b : ℝ) (S : Set ℂ) :
    stabilitySpectrumOf c d b S ⊆ imaginaryAxis ↔
      ∀ lam ∈ S,
        (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).im = 0 ∧
          (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).re ≤ 0 := by
  refine ⟨fun hsub lam hlam ↦ ?_, fun hP _ ⟨lam, hlam, hsq⟩ ↦
    (mem_imaginaryAxis_of_sq_eq_four_mul_charPolyP hsq).mpr (hP lam hlam)⟩
  obtain ⟨Λ, hΛ⟩ := IsAlgClosed.exists_pow_nat_eq
    (4 * charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam) (by norm_num : 0 < 2)
  exact (mem_imaginaryAxis_of_sq_eq_four_mul_charPolyP hΛ).mp (hsub ⟨lam, hlam, hΛ⟩)

/-! ### 2. Forward Inclusion: Lax Spectrum to Stability Spectrum -/

private lemma contDiff_two_hasDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    (∀ x : ℝ, HasDerivAt f (deriv f x) x) ∧
      (∀ x : ℝ, HasDerivAt (deriv f) (iteratedDeriv 2 f x) x) := by
  have h1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h2 : Differentiable ℝ (deriv f) :=
    (((contDiff_succ_iff_deriv (n :=
      1)).mp (by norm_num; exact hf)).2.2).differentiable (by norm_num)
  exact ⟨fun x ↦ (h1 x).hasDerivAt, fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (h2 x).hasDerivAt⟩

private lemma isBoundedScalar_of_periodic_norm {L : ℝ} {f : ℝ → ℂ}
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

private lemma isBoundedScalar_add {f g : ℝ → ℂ} (hf : IsBoundedScalar f) (hg : IsBoundedScalar g) :
    IsBoundedScalar (fun x ↦ f x + g x) := by
  rw [isBoundedScalar_iff] at hf hg ⊢
  rcases hf with ⟨Cf, hCf⟩; rcases hg with ⟨Cg, hCg⟩
  exact ⟨Cf + Cg, fun x ↦ (norm_add_le _ _).trans (add_le_add (hCf x) (hCg x))⟩

private lemma isBoundedScalar_sub {f g : ℝ → ℂ} (hf : IsBoundedScalar f) (hg : IsBoundedScalar g) :
    IsBoundedScalar (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using isBoundedScalar_add hf hg.neg

private lemma isBoundedScalar_mul {f g : ℝ → ℂ} (hf : IsBoundedScalar f) (hg : IsBoundedScalar g) :
    IsBoundedScalar (fun x ↦ f x * g x) := by
  rw [isBoundedScalar_iff] at hf hg ⊢
  rcases hf with ⟨Cf, hCf⟩; rcases hg with ⟨Cg, hCg⟩
  exact ⟨Cf * Cg, fun x ↦ by
    rw [norm_mul]; exact mul_le_mul (hCf x) (hCg x) (norm_nonneg _) ((norm_nonneg _).trans (hCf 0))⟩

private lemma isBoundedScalar_const (a : ℂ) : IsBoundedScalar (fun _ : ℝ ↦ a) := by
  rw [isBoundedScalar_iff]; exact ⟨‖a‖, fun _ ↦ le_rfl⟩

private lemma periodic_deriv_of_periodic {L : ℝ} {U : ℝ → ℝ} (hper : Function.Periodic U L) :
    Function.Periodic (deriv U) L := fun x ↦ by
  have hfun : (fun y ↦ U (y + L)) = U := funext hper
  simpa [hfun] using (deriv_comp_add_const U L x).symm

private lemma hasDerivAt_matMulVec {B : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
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

private lemma hasDerivAt_travelingLaxA_entry {c b : ℝ} {U : ℝ → ℝ}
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
  obtain ⟨hU1, hU2⟩ := contDiff_two_hasDerivAt hprof.1
  have hu : HasDerivAt (fun y : ℝ ↦ (U y : ℂ)) ((deriv U x : ℝ) : ℂ) x := (hU1 x).ofReal_comp
  have hu' : HasDerivAt (fun y : ℝ ↦ ((deriv U y : ℝ) : ℂ))
      ((iteratedDeriv 2 U x : ℝ) : ℂ) x := (hU2 x).ofReal_comp
  have hUeq : ∀ y : ℝ,
      2 * (U y : ℂ) ^ 3 + ((iteratedDeriv 2 U y : ℝ) : ℂ) - (c : ℂ) * (U y : ℂ) = (b : ℂ) := by
    intro y
    have hyc : ((iteratedDeriv 2 U y : ℝ) : ℂ) + 2 * (U y : ℂ) ^ 3 - (c : ℂ) * (U y : ℂ) =
        (b : ℂ) := by exact_mod_cast hprof.2 y
    linear_combination hyc
  have hu2 : HasDerivAt (fun y : ℝ ↦ (U y : ℂ) ^ 2) (2 * (U x : ℂ) * ((deriv U x : ℝ) : ℂ)) x := by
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

/-- Action of the traveling-wave Lax matrix `A(x, λ)` preserves solutions of the spatial AKNS
Lax ODE `Ψ' = L(U, λ) Ψ` whenever `U` satisfies the second-order profile equation. -/
theorem IsLaxODESolution.mulVec_travelingLaxA {c b : ℝ} {U : ℝ → ℝ} {lam : ℂ} {p q : ℝ → ℂ}
    (hprof : IsTravelingProfile2 c b U) (hpq : IsLaxODESolution U lam p q) :
    IsLaxODESolution U lam
      (fun x ↦ (travelingLaxA (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ)
        ((iteratedDeriv 2 U x : ℝ) : ℂ) lam *ᵥ ![p x, q x]) 0)
      (fun x ↦ (travelingLaxA (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ)
        ((iteratedDeriv 2 U x : ℝ) : ℂ) lam *ᵥ ![p x, q x]) 1) := by
  rw [isLaxODESolution_iff] at hpq ⊢
  intro x
  have hv : HasDerivAt (fun y : ℝ ↦ (![p y, q y] : Fin 2 → ℂ))
      (laxL (U x : ℂ) lam *ᵥ ![p x, q x]) x := hasDerivAt_pi.mpr fun i ↦ by
    match i with
    | 0 => simpa [laxL_mulVec] using (hpq x).1
    | 1 => simpa [laxL_mulVec] using (hpq x).2
  have hd := hasDerivAt_matMulVec (hasDerivAt_travelingLaxA_entry hprof lam x) hv
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sub_add_cancel] at hd
  exact ⟨by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hasDerivAt_pi.mp hd 0,
    by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using
      hasDerivAt_pi.mp hd 1⟩

/-- Forward spectral correspondence: for a non-constant, smooth, even, `L`-periodic traveling-wave
profile `U`, every `Λ` with `Λ^2 = 4 P(λ)` and `λ ∈ laxSpectrum U` belongs to
`stabilitySpectrum c U`. -/
theorem stabilitySpectrumOf_subset_stabilitySpectrum {c b d L : ℝ} {U : ℝ → ℝ}
    (hL : 0 < L) (hper : Function.Periodic U L) (heven : ∀ x : ℝ, U (-x) = U x)
    (hprof : IsTravelingProfile2 c b U) (hinv : IsFirstOrderInvariant c b d U)
    (hnc : ∃ x₁ x₂ : ℝ, U x₁ ≠ U x₂) :
    stabilitySpectrumOf c d b (laxSpectrum U) ⊆ stabilitySpectrum c U := by
  rintro Λ ⟨lam, hlam, hsq⟩
  set Ω : ℂ := Λ / 2
  have h2Ω : 2 * Ω = Λ := by dsimp only [Ω]; ring
  have hΩsq : Ω ^ 2 = charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam := by
    have h4 : (2 * Ω) ^ 2 = 4 * charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam := by rwa [h2Ω]
    linear_combination h4 / 4
  rw [mem_laxSpectrum_iff_bounded] at hlam
  rcases hlam with ⟨p, q, hne, hp_bdd, hq_bdd, hpq⟩
  have hprof' := (isTravelingProfile2_iff c b U).mp hprof
  have hinv' := (isFirstOrderInvariant_iff c b d U).mp hinv
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun x ↦
    travelingLaxA (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ)
      ((iteratedDeriv 2 U x : ℝ) : ℂ) lam
  have hU_bdd : IsBoundedScalar (fun x : ℝ ↦ (U x : ℂ)) :=
    isBoundedScalar_of_periodic_norm hL (Complex.continuous_ofReal.comp hprof'.1.continuous)
      (fun x ↦ by simp [hper x])
  have hU'_bdd : IsBoundedScalar (fun x : ℝ ↦ ((deriv U x : ℝ) : ℂ)) :=
    isBoundedScalar_of_periodic_norm hL (Complex.continuous_ofReal.comp
      (((contDiff_succ_iff_deriv (n := 1)).mp (by norm_num; exact hprof'.1)).2.2.continuous))
      (fun x ↦ by simp [periodic_deriv_of_periodic hper x])
  have hUeq : ∀ x : ℝ,
      2 * (U x : ℂ) ^ 3 + ((iteratedDeriv 2 U x : ℝ) : ℂ) - (c : ℂ) * (U x : ℂ) = (b : ℂ) := by
    intro x
    have hxc : ((iteratedDeriv 2 U x : ℝ) : ℂ) + 2 * (U x : ℂ) ^ 3 - (c : ℂ) * (U x : ℂ) =
        (b : ℂ) := by exact_mod_cast hprof'.2 x
    linear_combination hxc
  have hA00_bdd : IsBoundedScalar (fun x ↦ A x 0 0) := by
    have h : (fun x ↦ A x 0 0) = fun x ↦ -4 * lam ^ 3 + (c : ℂ) * lam -
        2 * lam * ((U x : ℂ) * (U x : ℂ)) := by ext x; simp [A]; ring
    rw [h]
    exact isBoundedScalar_sub (isBoundedScalar_const _)
      (isBoundedScalar_mul (isBoundedScalar_const _) (isBoundedScalar_mul hU_bdd hU_bdd))
  have hA01_bdd : IsBoundedScalar (fun x ↦ A x 0 1) := by
    have h : (fun x ↦ A x 0 1) =
        fun x ↦ -(4 * lam ^ 2 * (U x : ℂ) + (b : ℂ) + 2 * lam * ((deriv U x : ℝ) : ℂ)) := by
      ext x; simp only [A, travelingLaxA_apply_zero_one]; linear_combination -(hUeq x)
    rw [h]
    exact (isBoundedScalar_add (isBoundedScalar_add
      (isBoundedScalar_mul (isBoundedScalar_const _) hU_bdd) (isBoundedScalar_const _))
      (isBoundedScalar_mul (isBoundedScalar_const _) hU'_bdd)).neg
  have hA10_bdd : IsBoundedScalar (fun x ↦ A x 1 0) := by
    have h : (fun x ↦ A x 1 0) =
        fun x ↦ 4 * lam ^ 2 * (U x : ℂ) + (b : ℂ) - 2 * lam * ((deriv U x : ℝ) : ℂ) := by
      ext x; simp only [A, travelingLaxA_apply_one_zero]; linear_combination hUeq x
    rw [h]
    exact isBoundedScalar_sub (isBoundedScalar_add
      (isBoundedScalar_mul (isBoundedScalar_const _) hU_bdd) (isBoundedScalar_const _))
      (isBoundedScalar_mul (isBoundedScalar_const _) hU'_bdd)
  have hA11_bdd : IsBoundedScalar (fun x ↦ A x 1 1) := by
    have h : (fun x ↦ A x 1 1) = fun x ↦ -(A x 0 0) := by ext x; simp [A]; ring
    rw [h]; exact hA00_bdd.neg
  let p₁ : ℝ → ℂ := fun x ↦ (A x *ᵥ ![p x, q x]) 0 + Ω * p x
  let q₁ : ℝ → ℂ := fun x ↦ (A x *ᵥ ![p x, q x]) 1 + Ω * q x
  have hApq := (isLaxODESolution_iff ..).mp (hpq.mulVec_travelingLaxA hprof)
  have hpq' := (isLaxODESolution_iff ..).mp hpq
  have hpq₁ : IsLaxODESolution U lam p₁ q₁ := (isLaxODESolution_iff ..).mpr fun x ↦
    ⟨by convert (hApq x).1.fun_add ((hpq' x).1.const_mul Ω) using 1; dsimp [p₁, q₁]; ring,
     by convert (hApq x).2.fun_add ((hpq' x).2.const_mul Ω) using 1; dsimp [p₁, q₁]; ring⟩
  have hA_eig : ∀ x : ℝ, A x *ᵥ ![p₁ x, q₁ x] = Ω • ![p₁ x, q₁ x] := fun x ↦ by
    have h4c : ((iteratedDeriv 2 U x : ℝ) : ℂ) + 2 * (U x : ℂ) ^ 3 - (c : ℂ) * (U x : ℂ) =
        (b : ℂ) := by exact_mod_cast hprof'.2 x
    have h5c : ((deriv U x : ℝ) : ℂ) ^ 2 + (U x : ℂ) ^ 4 - (c : ℂ) * (U x : ℂ) ^ 2 -
        2 * (b : ℂ) * (U x : ℂ) = (d : ℂ) := by
      have h1 := hinv'.2 x; rw [quarticQ_apply] at h1
      exact_mod_cast (by linarith : deriv U x ^ 2 + U x ^ 4 - c * U x ^ 2 - 2 * b * U x = d)
    have hAsq : A x * A x = (Ω ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hΩsq]; exact travelingLaxA_sq_eq_charPolyP_smul_one lam h4c h5c
    have hvec₁ : (![p₁ x, q₁ x] : Fin 2 → ℂ) = (A x + Ω • 1) *ᵥ ![p x, q x] := by
      ext i; fin_cases i <;> simp [p₁, q₁, Matrix.add_mulVec, Matrix.smul_mulVec]
    rw [hvec₁, Matrix.mulVec_mulVec, Matrix.mul_add, hAsq, Matrix.mul_smul, Matrix.mul_one,
      sq, ← smul_smul, ← smul_add, add_comm (Ω • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (A x),
      Matrix.smul_mulVec]
  by_cases hne₁ : ∃ x : ℝ, p₁ x ≠ 0 ∨ q₁ x ≠ 0
  · have hp₁_bdd : IsBoundedScalar p₁ := by
      have h : p₁ = fun x ↦ (A x 0 0 * p x + A x 0 1 * q x) + Ω * p x := by
        ext x; simp [p₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h]
      exact isBoundedScalar_add (isBoundedScalar_add (isBoundedScalar_mul hA00_bdd hp_bdd)
        (isBoundedScalar_mul hA01_bdd hq_bdd))
          (isBoundedScalar_mul (isBoundedScalar_const Ω) hp_bdd)
    have hq₁_bdd : IsBoundedScalar q₁ := by
      have h : q₁ = fun x ↦ (A x 1 0 * p x + A x 1 1 * q x) + Ω * q x := by
        ext x; simp [q₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h]
      exact isBoundedScalar_add (isBoundedScalar_add (isBoundedScalar_mul hA10_bdd hp_bdd)
        (isBoundedScalar_mul hA11_bdd hq_bdd))
          (isBoundedScalar_mul (isBoundedScalar_const Ω) hq_bdd)
    rw [← h2Ω]
    exact two_mul_omega_mem_stabilitySpectrum hprof'.1 hnc
      ((isSeparatedLaxEigenfunction_iff ..).mpr ⟨hpq₁, hA_eig⟩) hne₁ hp₁_bdd hq₁_bdd
  · push Not at hne₁
    have hsep_neg : IsSeparatedLaxEigenfunction c U lam (-Ω) p q :=
      (isSeparatedLaxEigenfunction_iff ..).mpr ⟨hpq, fun x ↦ by
        ext i; match i with
        | 0 =>
          have h0 : (A x *ᵥ ![p x, q x]) 0 + Ω * p x = 0 := (hne₁ x).1
          simp only [A, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0 ⊢
          linear_combination h0
        | 1 =>
          have h1 : (A x *ᵥ ![p x, q x]) 1 + Ω * q x = 0 := (hne₁ x).2
          simp only [A, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
            Matrix.cons_val_fin_one] at h1 ⊢
          linear_combination h1⟩
    obtain ⟨x₀, hx₀⟩ := hne
    rw [← h2Ω]
    exact two_mul_omega_mem_stabilitySpectrum hprof'.1 hnc
      (by simpa using hsep_neg.even_flip heven) ⟨-x₀, by simpa using hx₀.symm⟩
      hq_bdd.comp_neg hp_bdd.comp_neg

end Papers.arxiv_2501_15621

