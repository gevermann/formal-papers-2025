module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Masyutka, Mikhail Moklyachuk,
   Maria Sidei, "Interpolation Problem for Multidimensional Stationary Processes with Missing
   Observations", arXiv:2511.07240, https://arxiv.org/abs/2511.07240. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07240.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# General Minimax Approach and Subdifferential Optimality

Formalization of Section 3 of Masyutka, Moklyachuk, and Sidei, *Interpolation Problem for
Multidimensional Stationary Processes with Missing Observations* (`arXiv:2511.07240`,
*Stat. Optim. Inf. Comput.* 7 (2019), 118–136), proved under standard Lean axioms.

## Main declarations

* `optimalErrorVec`, `optimalCharVec`: conjugate column vectors representing
  $\overline{A_s(\lambda) - h^0(\lambda)}$ and $\overline{h^0(\lambda)}$.
* `trace_transpose_mul_re_eq_hsInner_re`, `star_sub_optimalSpectralChar`,
  `star_optimalSpectralChar`, `sandwich_rankOneMatrix_sub_optimalSpectralChar`,
  `sandwich_rankOneMatrix_optimalSpectralChar`:
  Hermitian transpose-trace, inverse, and rank-one congruence identities for the optimal
  spectral characteristic.
* `mseFunctional_eq_trace_integral`, `mseFunctional_eq_trace_integral_of_sandwich`,
  `mseFunctional_optimalSpectralChar_eq_trace_integral`: linear trace-integral representation of
  $\Delta(h^0; F, G)$.
* `lemma_extrem`, `lemma_extrem_char`: Lemma 3.1 (`\label{extrem}`), characterizing least
  favorable spectral densities via the constrained optimization problem in $L_2(S)$.
* `corollary_extrem2`, `corollary_extrem2_char`: Corollary 3.1 (`\label{extrem2}`), noiseless
  specialization for $F^0 \in D_F$.
* `zero_mem_subdifferential_iff`, `saddle_point_of_subdifferential`,
  `lemma_subdifferential_minimax`: saddle-point inequalities and Lemma 3.2 (`\label{8}`),
  deriving least favorability and minimax-robustness from $0 \in \partial \Delta_D(F^0, G^0)$.
* `zero_mem_subdifferential_of_kkt_trace_bound`, `zero_mem_subdifferential_of_optimal_kkt`,
  `zero_mem_subdifferential_noiseless_of_kkt`:
  KKT-to-subdifferential optimality bridges for concrete admissible spectral density classes.

## Source correspondence

Corresponds to `ArXiv-SOIC-2018-mult-int-proc.tex`
(`arXiv:2511.07240`), Section 3 (`\label{extrem}`, `\label{extrem2}`, `\label{7}`, `\label{8}`).
-/

public section

open Complex ComplexConjugate Filter MeasureTheory
open scoped ComplexOrder Matrix Topology

namespace Papers.arxiv_2511_07240

section MatrixIdentities

variable {ι : Type*} [Fintype ι]

private lemma mul_nonsing_inv_of_isUnit [DecidableEq ι] {S : Matrix ι ι ℂ} (hu : IsUnit S) :
    S * S⁻¹ = 1 :=
  Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hu)

private lemma nonsing_inv_mul_of_isUnit [DecidableEq ι] {S : Matrix ι ι ℂ} (hu : IsUnit S) :
    S⁻¹ * S = 1 :=
  Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hu)

/-- For complex matrices $B, F$,
$\mathrm{Re}\,\mathrm{Tr}(B^\top F) = \mathrm{Re}\,\langle B, F \rangle$. -/
theorem trace_transpose_mul_re_eq_hsInner_re {B F : Matrix ι ι ℂ} :
    (Matrix.trace (Bᵀ * F)).re = (hsInner B F).re := rfl

/-- The inverse of an invertible Hermitian complex matrix is Hermitian. -/
theorem isHermitian_nonsing_inv [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S.IsHermitian) (hu : IsUnit S) :
    S⁻¹.IsHermitian := by
  have hmul : S * S⁻¹ = 1 := mul_nonsing_inv_of_isUnit hu
  have hconj : S⁻¹ᴴ * S = 1 := by
    have h1 := congrArg Matrix.conjTranspose hmul
    simpa [Matrix.conjTranspose_mul, hS.eq] using h1
  calc
    S⁻¹ᴴ = S⁻¹ᴴ * 1 := (Matrix.mul_one _).symm
    _ = S⁻¹ᴴ * (S * S⁻¹) := by rw [hmul]
    _ = (S⁻¹ᴴ * S) * S⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * S⁻¹ := by rw [hconj]
    _ = S⁻¹ := Matrix.one_mul _

/-- Entrywise conjugate symmetry of the inverse of an invertible Hermitian matrix:
$\overline{(S^{-1})_{lr}} = (S^{-1})_{rl}$. -/
theorem nonsing_inv_star_apply [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S.IsHermitian) (hu : IsUnit S) (l r : ι) :
    star (S⁻¹ l r) = S⁻¹ r l := by
  have hinv := isHermitian_nonsing_inv hS hu
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hinv r) l

/-- Congruence of a rank-one outer product by a Hermitian matrix $S$:
$S (w w^*) S = (S w)(S w)^*$. -/
theorem mul_rankOneMatrix_mul_of_isHermitian {S : Matrix ι ι ℂ}
    (hS : S.IsHermitian) (w : ι → ℂ) :
    S * rankOneMatrix w * S = rankOneMatrix (fun i ↦ ∑ r : ι, S i r * w r) := by
  ext i j
  simp only [Matrix.mul_apply, rankOneMatrix_apply]
  have hright : ∑ s : ι, star (w s) * S s j = star (∑ s : ι, S j s * w s) := by
    simp only [star_sum, star_mul']
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsj : star (S j s) = S s j := hS.apply s j
    rw [hsj, mul_comm]
  calc
    ∑ s : ι, (∑ r : ι, S i r * (w r * star (w s))) * S s j
      = ∑ s : ι, (∑ r : ι, S i r * w r) * (star (w s) * S s j) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
    _ = (∑ r : ι, S i r * w r) * ∑ s : ι, star (w s) * S s j := by
          rw [← Finset.mul_sum]
    _ = (∑ r : ι, S i r * w r) * star (∑ s : ι, S j s * w s) := by
          rw [hright]

/-- Two-sided cancellation of an invertible matrix factor: $S A S = S B S \implies A = B$. -/
theorem eq_of_unit_mul_mul_eq [DecidableEq ι] {S A B : Matrix ι ι ℂ}
    (hu : IsUnit S) (h : S * A * S = S * B * S) :
    A = B := by
  have hL : S⁻¹ * S = 1 := nonsing_inv_mul_of_isUnit hu
  have hR : S * S⁻¹ = 1 := mul_nonsing_inv_of_isUnit hu
  have h1 := congrArg (fun M ↦ S⁻¹ * M * S⁻¹) h
  calc
    A = 1 * A * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (S⁻¹ * S) * A * (S * S⁻¹) := by rw [hL, hR]
    _ = S⁻¹ * (S * A * S) * S⁻¹ := by simp only [Matrix.mul_assoc]
    _ = S⁻¹ * (S * B * S) * S⁻¹ := h1
    _ = (S⁻¹ * S) * B * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 * B * 1 := by rw [hL, hR]
    _ = B := by rw [Matrix.one_mul, Matrix.mul_one]

private lemma trace_mul_eq_of_unit_mul_mul_eq [DecidableEq ι] {S M₁ M₂ : Matrix ι ι ℂ}
    (hu : IsUnit S) (h : S * M₁ * S = S * M₂ * S) (X : Matrix ι ι ℂ) :
    Matrix.trace (M₁ * X) = Matrix.trace (M₂ * X) := by
  rw [eq_of_unit_mul_mul_eq hu h]

/-- Conjugate column vector $u^0(\lambda) = (F^0(\lambda) + G^0(\lambda))^{-1}
(G^0(\lambda)^\top \overline{A_s(\lambda)} + \overline{C_s^0(\lambda)})$ representing
$\overline{A_s(\lambda) - h^0(\lambda)}$. -/
@[expose] noncomputable def optimalErrorVec (As Cs0 : ℝ → ι → ℂ) [DecidableEq ι]
    (F0 G0 : ℝ → Matrix ι ι ℂ) (lam : ℝ) : ι → ℂ :=
  fun r ↦ ∑ l : ι, (F0 lam + G0 lam)⁻¹ r l *
    star (∑ m : ι, As lam m * G0 lam m l + Cs0 lam l)

@[simp]
lemma optimalErrorVec_apply (As Cs0 : ℝ → ι → ℂ) [DecidableEq ι]
    (F0 G0 : ℝ → Matrix ι ι ℂ) (lam : ℝ) (r : ι) :
    optimalErrorVec As Cs0 F0 G0 lam r =
      ∑ l : ι, (F0 lam + G0 lam)⁻¹ r l *
        star (∑ m : ι, As lam m * G0 lam m l + Cs0 lam l) := rfl

/-- Conjugate column vector $v^0(\lambda) = (F^0(\lambda) + G^0(\lambda))^{-1}
(F^0(\lambda)^\top \overline{A_s(\lambda)} - \overline{C_s^0(\lambda)})$ representing
$\overline{h^0(\lambda)}$. -/
@[expose] noncomputable def optimalCharVec (As Cs0 : ℝ → ι → ℂ) [DecidableEq ι]
    (F0 G0 : ℝ → Matrix ι ι ℂ) (lam : ℝ) : ι → ℂ :=
  fun r ↦ ∑ l : ι, (F0 lam + G0 lam)⁻¹ r l *
    star (∑ m : ι, As lam m * F0 lam m l - Cs0 lam l)

@[simp]
lemma optimalCharVec_apply (As Cs0 : ℝ → ι → ℂ) [DecidableEq ι]
    (F0 G0 : ℝ → Matrix ι ι ℂ) (lam : ℝ) (r : ι) :
    optimalCharVec As Cs0 F0 G0 lam r =
      ∑ l : ι, (F0 lam + G0 lam)⁻¹ r l *
        star (∑ m : ι, As lam m * F0 lam m l - Cs0 lam l) := rfl

/-- Coordinate expansion of $A_s(\lambda) - h^0(\lambda)$ for $h^0 = h(F^0, G^0)$ when
$F^0(\lambda) + G^0(\lambda)$ is invertible. -/
theorem sub_optimalSpectralChar_apply_factor [DecidableEq ι] (As Cs0 : ℝ → ι → ℂ)
    (F0 G0 : ℝ → Matrix ι ι ℂ) (lam : ℝ)
    (hu : IsUnit (F0 lam + G0 lam)) (r : ι) :
    As lam r - optimalSpectralChar As Cs0 F0 G0 lam r =
      ∑ l : ι, (∑ k : ι, As lam k * G0 lam k l + Cs0 lam l) * (F0 lam + G0 lam)⁻¹ l r := by
  have hsum : (F0 lam + G0 lam) * (F0 lam + G0 lam)⁻¹ = 1 := mul_nonsing_inv_of_isUnit hu
  have hF_inv : ∀ k : ι, (F0 lam * (F0 lam + G0 lam)⁻¹) k r =
      (1 : Matrix ι ι ℂ) k r - (G0 lam * (F0 lam + G0 lam)⁻¹) k r := by
    intro k
    have hk := congrFun (congrFun hsum k) r
    rw [Matrix.add_mul, Matrix.add_apply] at hk
    exact eq_sub_of_add_eq hk
  simp only [optimalSpectralChar_apply, hF_inv, Matrix.one_apply, Matrix.mul_apply]
  have hA : ∑ k : ι, As lam k * (if k = r then (1 : ℂ) else 0) = As lam r := by
    simp
  have hexpand :
      ∑ k : ι, (As lam k * ((if k = r then (1 : ℂ) else 0) -
          ∑ l : ι, G0 lam k l * (F0 lam + G0 lam)⁻¹ l r) -
        Cs0 lam k * (F0 lam + G0 lam)⁻¹ k r) =
      As lam r -
        ∑ l : ι, (∑ k : ι, As lam k * G0 lam k l + Cs0 lam l) * (F0 lam + G0 lam)⁻¹ l r := by
    simp only [mul_sub, Finset.sum_sub_distrib, hA]
    have hdouble :
        ∑ k : ι, As lam k * ∑ l : ι, G0 lam k l * (F0 lam + G0 lam)⁻¹ l r =
        ∑ l : ι, (∑ k : ι, As lam k * G0 lam k l) * (F0 lam + G0 lam)⁻¹ l r := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hdouble]
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  rw [hexpand, sub_sub_cancel]

/-- Coordinate expansion of $h^0(\lambda) = h(F^0, G^0)(\lambda)$ in terms of
$(A_s^\top F^0 - C_s^{0\top})(F^0 + G^0)^{-1}$. -/
theorem optimalSpectralChar_apply_factor [DecidableEq ι] (As Cs0 : ℝ → ι → ℂ)
    (F0 G0 : ℝ → Matrix ι ι ℂ) (lam : ℝ) (r : ι) :
    optimalSpectralChar As Cs0 F0 G0 lam r =
      ∑ l : ι, (∑ k : ι, As lam k * F0 lam k l - Cs0 lam l) * (F0 lam + G0 lam)⁻¹ l r := by
  simp only [optimalSpectralChar_apply, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Conjugate vector identity $\overline{A_s(\lambda) - h^0(\lambda)} = u^0(\lambda)$ for
Hermitian $F^0(\lambda), G^0(\lambda)$ with $F^0(\lambda) + G^0(\lambda)$ invertible. -/
theorem star_sub_optimalSpectralChar [DecidableEq ι] (As Cs0 : ℝ → ι → ℂ)
    (F0 G0 : ℝ → Matrix ι ι ℂ) (lam : ℝ)
    (hF0 : (F0 lam).IsHermitian) (hG0 : (G0 lam).IsHermitian)
    (hu : IsUnit (F0 lam + G0 lam)) :
    star (As lam - optimalSpectralChar As Cs0 F0 G0 lam) =
      optimalErrorVec As Cs0 F0 G0 lam := by
  ext r
  simp only [Pi.star_apply, Pi.sub_apply,
    sub_optimalSpectralChar_apply_factor As Cs0 F0 G0 lam hu r,
    optimalErrorVec_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [nonsing_inv_star_apply (hF0.add hG0) hu l r, mul_comm]

/-- Dual form $A_s(\lambda) - h^0(\lambda) = \overline{u^0(\lambda)}$. -/
theorem sub_optimalSpectralChar_eq_star_errorVec [DecidableEq ι] (As Cs0 : ℝ → ι → ℂ)
    (F0 G0 : ℝ → Matrix ι ι ℂ) (lam : ℝ)
    (hF0 : (F0 lam).IsHermitian) (hG0 : (G0 lam).IsHermitian)
    (hu : IsUnit (F0 lam + G0 lam)) :
    As lam - optimalSpectralChar As Cs0 F0 G0 lam =
      star (optimalErrorVec As Cs0 F0 G0 lam) := by
  rw [← star_sub_optimalSpectralChar As Cs0 F0 G0 lam hF0 hG0 hu, star_star]

/-- Conjugate vector identity $\overline{h^0(\lambda)} = v^0(\lambda)$ for Hermitian
$F^0(\lambda), G^0(\lambda)$ with $F^0(\lambda) + G^0(\lambda)$ invertible. -/
theorem star_optimalSpectralChar [DecidableEq ι] (As Cs0 : ℝ → ι → ℂ)
    (F0 G0 : ℝ → Matrix ι ι ℂ) (lam : ℝ)
    (hF0 : (F0 lam).IsHermitian) (hG0 : (G0 lam).IsHermitian)
    (hu : IsUnit (F0 lam + G0 lam)) :
    star (optimalSpectralChar As Cs0 F0 G0 lam) =
      optimalCharVec As Cs0 F0 G0 lam := by
  ext r
  simp only [Pi.star_apply, optimalSpectralChar_apply_factor As Cs0 F0 G0 lam r,
    optimalCharVec_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [nonsing_inv_star_apply (hF0.add hG0) hu l r, mul_comm]

/-- Dual form $h^0(\lambda) = \overline{v^0(\lambda)}$. -/
theorem optimalSpectralChar_eq_star_charVec [DecidableEq ι] (As Cs0 : ℝ → ι → ℂ)
    (F0 G0 : ℝ → Matrix ι ι ℂ) (lam : ℝ)
    (hF0 : (F0 lam).IsHermitian) (hG0 : (G0 lam).IsHermitian)
    (hu : IsUnit (F0 lam + G0 lam)) :
    optimalSpectralChar As Cs0 F0 G0 lam =
      star (optimalCharVec As Cs0 F0 G0 lam) := by
  rw [← star_optimalSpectralChar As Cs0 F0 G0 lam hF0 hG0 hu, star_star]

/-- First sandwich congruence identity:
$(F^0(\lambda) + G^0(\lambda)) \mathrm{rankOneMatrix}(\overline{A_s(\lambda) - h^0(\lambda)})
(F^0(\lambda) + G^0(\lambda)) =
\mathrm{rankOneMatrix}(\overline{G^0(\lambda)^\top A_s(\lambda) + C_s^0(\lambda)})$. -/
theorem sandwich_rankOneMatrix_sub_optimalSpectralChar [DecidableEq ι] (As Cs0 : ℝ → ι → ℂ)
    (F0 G0 : ℝ → Matrix ι ι ℂ) (lam : ℝ)
    (hF0 : (F0 lam).IsHermitian) (hG0 : (G0 lam).IsHermitian)
    (hu : IsUnit (F0 lam + G0 lam)) :
    (F0 lam + G0 lam) *
      rankOneMatrix (star (As lam - optimalSpectralChar As Cs0 F0 G0 lam)) *
      (F0 lam + G0 lam) =
    rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)) := by
  rw [star_sub_optimalSpectralChar As Cs0 F0 G0 lam hF0 hG0 hu,
    mul_rankOneMatrix_mul_of_isHermitian (hF0.add hG0)]
  congr 1
  ext i
  have hmul : (F0 lam + G0 lam) * (F0 lam + G0 lam)⁻¹ = 1 := mul_nonsing_inv_of_isUnit hu
  simp only [optimalErrorVec_apply, Pi.star_apply]
  calc
    ∑ r : ι, (F0 lam + G0 lam) i r *
        ∑ l : ι, (F0 lam + G0 lam)⁻¹ r l * star (∑ m : ι, As lam m * G0 lam m l + Cs0 lam l)
      = ∑ l : ι, (∑ r : ι, (F0 lam + G0 lam) i r * (F0 lam + G0 lam)⁻¹ r l) *
          star (∑ m : ι, As lam m * G0 lam m l + Cs0 lam l) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          ring
    _ = ∑ l : ι, (1 : Matrix ι ι ℂ) i l *
          star (∑ m : ι, As lam m * G0 lam m l + Cs0 lam l) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hil := congrFun (congrFun hmul i) l
          rw [Matrix.mul_apply] at hil
          rw [hil]
    _ = star (∑ m : ι, As lam m * G0 lam m i + Cs0 lam i) := by
          simp [Matrix.one_apply]

/-- Second sandwich congruence identity (repaired from eq. in Section 3):
$(F^0(\lambda) + G^0(\lambda)) \mathrm{rankOneMatrix}(\overline{h^0(\lambda)})
(F^0(\lambda) + G^0(\lambda)) =
\mathrm{rankOneMatrix}(\overline{F^0(\lambda)^\top A_s(\lambda) - C_s^0(\lambda)})$. -/
theorem sandwich_rankOneMatrix_optimalSpectralChar [DecidableEq ι] (As Cs0 : ℝ → ι → ℂ)
    (F0 G0 : ℝ → Matrix ι ι ℂ) (lam : ℝ)
    (hF0 : (F0 lam).IsHermitian) (hG0 : (G0 lam).IsHermitian)
    (hu : IsUnit (F0 lam + G0 lam)) :
    (F0 lam + G0 lam) *
      rankOneMatrix (star (optimalSpectralChar As Cs0 F0 G0 lam)) *
      (F0 lam + G0 lam) =
    rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)) := by
  rw [star_optimalSpectralChar As Cs0 F0 G0 lam hF0 hG0 hu,
    mul_rankOneMatrix_mul_of_isHermitian (hF0.add hG0)]
  congr 1
  ext i
  have hmul : (F0 lam + G0 lam) * (F0 lam + G0 lam)⁻¹ = 1 := mul_nonsing_inv_of_isUnit hu
  simp only [optimalCharVec_apply, Pi.star_apply]
  calc
    ∑ r : ι, (F0 lam + G0 lam) i r *
        ∑ l : ι, (F0 lam + G0 lam)⁻¹ r l * star (∑ m : ι, As lam m * F0 lam m l - Cs0 lam l)
      = ∑ l : ι, (∑ r : ι, (F0 lam + G0 lam) i r * (F0 lam + G0 lam)⁻¹ r l) *
          star (∑ m : ι, As lam m * F0 lam m l - Cs0 lam l) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          ring
    _ = ∑ l : ι, (1 : Matrix ι ι ℂ) i l *
          star (∑ m : ι, As lam m * F0 lam m l - Cs0 lam l) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hil := congrFun (congrFun hmul i) l
          rw [Matrix.mul_apply] at hil
          rw [hil]
    _ = star (∑ m : ι, As lam m * F0 lam m i - Cs0 lam i) := by
          simp [Matrix.one_apply]

/-- Noiseless specialization $G^0 = 0$ of the optimal spectral characteristic when $F^0(\lambda)$
is invertible: $h(F^0, 0)(\lambda) = h(F^0)(\lambda)$. -/
theorem optimalSpectralChar_zero_right [DecidableEq ι] (As Cs0 : ℝ → ι → ℂ)
    (F0 : ℝ → Matrix ι ι ℂ) (lam : ℝ) (hu : IsUnit (F0 lam)) :
    optimalSpectralChar As Cs0 F0 0 lam =
      noiselessOptimalSpectralChar As Cs0 F0 lam := by
  have hmul : F0 lam * (F0 lam)⁻¹ = 1 := mul_nonsing_inv_of_isUnit hu
  ext r
  simp only [optimalSpectralChar_apply, noiselessOptimalSpectralChar_apply, Pi.zero_apply,
    add_zero, Finset.sum_sub_distrib]
  congr 1
  have h1 : ∀ k : ι, (F0 lam * (F0 lam)⁻¹) k r = if k = r then 1 else 0 := by
    intro k
    rw [hmul, Matrix.one_apply]
  simp [h1]

/-- Noiseless sandwich congruence identity ($G^0 = 0$):
$F^0(\lambda) \mathrm{rankOneMatrix}(\overline{A_s(\lambda) - h(F^0)(\lambda)}) F^0(\lambda) =
\mathrm{rankOneMatrix}(\overline{C_s^0(\lambda)})$. -/
theorem sandwich_rankOneMatrix_sub_noiselessOptimalSpectralChar [DecidableEq ι]
    (As Cs0 : ℝ → ι → ℂ) (F0 : ℝ → Matrix ι ι ℂ) (lam : ℝ)
    (hF0 : (F0 lam).IsHermitian) (hu : IsUnit (F0 lam)) :
    F0 lam *
      rankOneMatrix (star (As lam - noiselessOptimalSpectralChar As Cs0 F0 lam)) *
      F0 lam =
    rankOneMatrix (star (Cs0 lam)) := by
  have hu0 : IsUnit (F0 lam + (0 : ℝ → Matrix ι ι ℂ) lam) := by simpa using hu
  have h := sandwich_rankOneMatrix_sub_optimalSpectralChar As Cs0 F0 0 lam hF0
    Matrix.isHermitian_zero hu0
  rw [optimalSpectralChar_zero_right As Cs0 F0 lam hu] at h
  simpa using h

/-- Rank-one trace-integral representation of $\Delta(h^0; F, G)$ for any spectral
characteristic $h^0$ and spectral densities $F, G$. -/
theorem mseFunctional_eq_trace_integral (As h0 : ℝ → ι → ℂ)
    (F G : ℝ → Matrix ι ι ℂ) :
    mseFunctional As h0 F G =
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ,
        (Matrix.trace (rankOneMatrix (star (As lam - h0 lam)) * F lam)).re) +
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ,
        (Matrix.trace (rankOneMatrix (star (h0 lam)) * G lam)).re) := by
  rw [mseFunctional_def, spectralWeightedNormSq_def, spectralWeightedNormSq_def]
  simp_rw [trace_rankOneMatrix_star_mul]

/-- Trace-integral representation of $\Delta(h^0; F, G)$ via any matrix functions $M_F, M_G$
matching $\mathrm{rankOneMatrix}(\overline{A_s - h^0})$ and $\mathrm{rankOneMatrix}(\overline{h^0})$
under congruence by $F^0(\lambda) + G^0(\lambda)$. -/
theorem mseFunctional_eq_trace_integral_of_sandwich [DecidableEq ι] (As h0 : ℝ → ι → ℂ)
    (F0 G0 MF MG F G : ℝ → Matrix ι ι ℂ)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam + G0 lam))
    (hMF : ∀ lam : ℝ,
      (F0 lam + G0 lam) * rankOneMatrix (star (As lam - h0 lam)) * (F0 lam + G0 lam) =
        (F0 lam + G0 lam) * MF lam * (F0 lam + G0 lam))
    (hMG : ∀ lam : ℝ,
      (F0 lam + G0 lam) * rankOneMatrix (star (h0 lam)) * (F0 lam + G0 lam) =
        (F0 lam + G0 lam) * MG lam * (F0 lam + G0 lam)) :
    mseFunctional As h0 F G =
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (MF lam * F lam)).re) +
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (MG lam * G lam)).re) := by
  rw [mseFunctional_eq_trace_integral]
  have hI1 :
      ∫ lam : ℝ, (Matrix.trace (rankOneMatrix (star (As lam - h0 lam)) * F lam)).re =
        ∫ lam : ℝ, (Matrix.trace (MF lam * F lam)).re := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun lam ↦ ?_)
    dsimp only
    rw [trace_mul_eq_of_unit_mul_mul_eq (hu lam) (hMF lam) (F lam)]
  have hI2 :
      ∫ lam : ℝ, (Matrix.trace (rankOneMatrix (star (h0 lam)) * G lam)).re =
        ∫ lam : ℝ, (Matrix.trace (MG lam * G lam)).re := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun lam ↦ ?_)
    dsimp only
    rw [trace_mul_eq_of_unit_mul_mul_eq (hu lam) (hMG lam) (G lam)]
  rw [hI1, hI2]

/-- Explicit linear trace-integral formula for $\Delta(h(F^0, G^0); F, G)$ in Section 3
(repaired):
$$\Delta(h(F^0, G^0); F, G) = \frac{1}{2\pi}\int \mathrm{Re}\,\mathrm{Tr}(M_F^0(\lambda) F(\lambda))
\,d\lambda + \frac{1}{2\pi}\int \mathrm{Re}\,\mathrm{Tr}(M_G^0(\lambda) G(\lambda))\,d\lambda$$
with $M_F^0 = (F^0+G^0)^{-1} \mathrm{rankOneMatrix}(\overline{G^{0\top} A_s + C_s^0})
(F^0+G^0)^{-1}$ and $M_G^0 = (F^0+G^0)^{-1}
\mathrm{rankOneMatrix}(\overline{F^{0\top} A_s - C_s^0})(F^0+G^0)^{-1}$. -/
theorem mseFunctional_optimalSpectralChar_eq_trace_integral [DecidableEq ι] (As Cs0 : ℝ → ι → ℂ)
    (F0 G0 F G : ℝ → Matrix ι ι ℂ)
    (hF0 : ∀ lam : ℝ, (F0 lam).IsHermitian)
    (hG0 : ∀ lam : ℝ, (G0 lam).IsHermitian)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam + G0 lam)) :
    mseFunctional As (optimalSpectralChar As Cs0 F0 G0) F G =
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ,
        (Matrix.trace (((F0 lam + G0 lam)⁻¹ *
          rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)) *
          (F0 lam + G0 lam)⁻¹) * F lam)).re) +
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ,
        (Matrix.trace (((F0 lam + G0 lam)⁻¹ *
          rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)) *
          (F0 lam + G0 lam)⁻¹) * G lam)).re) := by
  refine mseFunctional_eq_trace_integral_of_sandwich As (optimalSpectralChar As Cs0 F0 G0)
    F0 G0 _ _ F G hu (fun lam ↦ ?_) (fun lam ↦ ?_)
  · have hmul : (F0 lam + G0 lam) * (F0 lam + G0 lam)⁻¹ = 1 := mul_nonsing_inv_of_isUnit (hu lam)
    have hinv : (F0 lam + G0 lam)⁻¹ * (F0 lam + G0 lam) = 1 := nonsing_inv_mul_of_isUnit (hu lam)
    rw [sandwich_rankOneMatrix_sub_optimalSpectralChar As Cs0 F0 G0 lam
      (hF0 lam) (hG0 lam) (hu lam)]
    calc
      rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r))
        = 1 * rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)) * 1 := by
            rw [Matrix.one_mul, Matrix.mul_one]
      _ = ((F0 lam + G0 lam) * (F0 lam + G0 lam)⁻¹) *
            rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)) *
            ((F0 lam + G0 lam)⁻¹ * (F0 lam + G0 lam)) := by
            rw [hmul, hinv]
      _ = (F0 lam + G0 lam) *
            ((F0 lam + G0 lam)⁻¹ *
              rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)) *
              (F0 lam + G0 lam)⁻¹) *
            (F0 lam + G0 lam) := by
            simp only [Matrix.mul_assoc]
  · have hmul : (F0 lam + G0 lam) * (F0 lam + G0 lam)⁻¹ = 1 := mul_nonsing_inv_of_isUnit (hu lam)
    have hinv : (F0 lam + G0 lam)⁻¹ * (F0 lam + G0 lam) = 1 := nonsing_inv_mul_of_isUnit (hu lam)
    rw [sandwich_rankOneMatrix_optimalSpectralChar As Cs0 F0 G0 lam
      (hF0 lam) (hG0 lam) (hu lam)]
    calc
      rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r))
        = 1 * rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)) * 1 := by
            rw [Matrix.one_mul, Matrix.mul_one]
      _ = ((F0 lam + G0 lam) * (F0 lam + G0 lam)⁻¹) *
            rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)) *
            ((F0 lam + G0 lam)⁻¹ * (F0 lam + G0 lam)) := by
            rw [hmul, hinv]
      _ = (F0 lam + G0 lam) *
            ((F0 lam + G0 lam)⁻¹ *
              rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)) *
              (F0 lam + G0 lam)⁻¹) *
            (F0 lam + G0 lam) := by
            simp only [Matrix.mul_assoc]

end MatrixIdentities

section LeastFavorableAndMinimax

variable {ι : Type*} [Fintype ι]

/-- **Lemma 3.1** (`\label{extrem}`): if $(F^0, G^0) \in D_F \times D_G$ satisfies the minimality
condition (`\label{minimal}`) and maximizes the $L_2(S)$ dual objective
$\mathrm{Re}(\langle \mathbf{R}_s \mathbf{a}, \mathbf{B}_s^{-1}\mathbf{R}_s \mathbf{a}\rangle +
\langle \mathbf{Q}_s \mathbf{a}, \mathbf{a}\rangle)$ over $D_F \times D_G$, then $(F^0, G^0)$
are least favorable in $D_F \times D_G$. -/
theorem lemma_extrem [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ) (As a : ℝ → ι → ℂ)
    (DF DG : Set (ℝ → Matrix ι ι ℂ))
    (F0 G0 : ℝ → Matrix ι ι ℂ)
    (hOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (cOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (hF0 : F0 ∈ DF) (hG0 : G0 ∈ DG)
    (hmin0 : MinimalityCond M N F0 G0)
    (hmin : ∀ F ∈ DF, ∀ G ∈ DG, MinimalityCond M N F G)
    (hmse : ∀ F ∈ DF, ∀ G ∈ DG, MinimalityCond M N F G →
      mseFunctional As (hOpt F G) F G =
        (missingL2Inner M N (opR M N F G a) (cOpt F G) +
          missingL2Inner M N (opQ M N F G a) a).re)
    (hmax : ∀ F ∈ DF, ∀ G ∈ DG,
      (missingL2Inner M N (opR M N F G a) (cOpt F G) +
        missingL2Inner M N (opQ M N F G a) a).re ≤
      (missingL2Inner M N (opR M N F0 G0 a) (cOpt F0 G0) +
        missingL2Inner M N (opQ M N F0 G0 a) a).re) :
    IsLeastFavorable As hOpt DF DG F0 G0 := by
  rw [isLeastFavorable_iff]
  refine ⟨hF0, hG0, fun F hF G hG ↦ ?_⟩
  rw [hmse F hF G hG (hmin F hF G hG), hmse F0 hF0 G0 hG0 hmin0]
  exact hmax F hF G hG

/-- Second part of **Lemma 3.1**: when $h(F^0, G^0)$ is given by formula (`\label{4}`) and lies
in $H_D$, the minimax spectral characteristic $h^0 = h(F^0, G^0)$ belongs to $H_D$ and satisfies
formula (`\label{4}`). -/
theorem lemma_extrem_char [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ) (As : ℝ → ι → ℂ)
    (DF DG : Set (ℝ → Matrix ι ι ℂ))
    (F0 G0 : ℝ → Matrix ι ι ℂ)
    (hOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (cOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (hmin0 : MinimalityCond M N F0 G0)
    (hopt_eq : MinimalityCond M N F0 G0 →
      hOpt F0 G0 = optimalSpectralChar As (residualTransform M N (cOpt F0 G0)) F0 G0)
    (hadm : optimalSpectralChar As (residualTransform M N (cOpt F0 G0)) F0 G0 ∈
      commonAdmissibleSubspace M N DF DG) :
    hOpt F0 G0 ∈ commonAdmissibleSubspace M N DF DG ∧
      hOpt F0 G0 = optimalSpectralChar As (residualTransform M N (cOpt F0 G0)) F0 G0 := by
  have hchar := hopt_eq hmin0
  exact ⟨hchar ▸ hadm, hchar⟩

/-- **Corollary 3.1** (`\label{extrem2}`): noiseless specialization of Lemma 3.1 for $F^0 \in D_F$
satisfying the noiseless minimality condition (`\label{minimal1}`) and maximizing
$\mathrm{Re}\langle \mathbf{B}_s^{-1} \mathbf{a}, \mathbf{a}\rangle$ over $D_F$. -/
theorem corollary_extrem2 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ) (As a : ℝ → ι → ℂ)
    (DF : Set (ℝ → Matrix ι ι ℂ))
    (F0 : ℝ → Matrix ι ι ℂ)
    (hOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (cOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (hF0 : F0 ∈ DF)
    (hmin0 : NoiselessMinimalityCond M N F0)
    (hmin : ∀ F ∈ DF, NoiselessMinimalityCond M N F)
    (hmse : ∀ F ∈ DF, NoiselessMinimalityCond M N F →
      mseFunctional As (hOpt F) F 0 = (missingL2Inner M N (cOpt F) a).re)
    (hmax : ∀ F ∈ DF,
      (missingL2Inner M N (cOpt F) a).re ≤ (missingL2Inner M N (cOpt F0) a).re) :
    IsLeastFavorable As (fun F _ ↦ hOpt F) DF {(0 : ℝ → Matrix ι ι ℂ)} F0 0 := by
  rw [isLeastFavorable_iff]
  refine ⟨hF0, Set.mem_singleton _, fun F hF G hG ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hG
  subst hG
  rw [hmse F hF (hmin F hF), hmse F0 hF0 hmin0]
  exact hmax F hF

/-- Second part of **Corollary 3.1**: when $h(F^0)$ is given by formula (`\label{spchar2}`) and
lies in $H_{D_F}$, $h^0 = h(F^0)$ belongs to $H_{D_F}$ and satisfies (`\label{spchar2}`). -/
theorem corollary_extrem2_char [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ) (As : ℝ → ι → ℂ)
    (DF : Set (ℝ → Matrix ι ι ℂ))
    (F0 : ℝ → Matrix ι ι ℂ)
    (hOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (cOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (hmin0 : NoiselessMinimalityCond M N F0)
    (hopt_eq : NoiselessMinimalityCond M N F0 →
      hOpt F0 = noiselessOptimalSpectralChar As (residualTransform M N (cOpt F0)) F0)
    (hadm : noiselessOptimalSpectralChar As (residualTransform M N (cOpt F0)) F0 ∈
      commonAdmissibleSubspace M N DF {(0 : ℝ → Matrix ι ι ℂ)}) :
    hOpt F0 ∈ commonAdmissibleSubspace M N DF {(0 : ℝ → Matrix ι ι ℂ)} ∧
      hOpt F0 = noiselessOptimalSpectralChar As (residualTransform M N (cOpt F0)) F0 := by
  have hchar := hopt_eq hmin0
  exact ⟨hchar ▸ hadm, hchar⟩

private lemma minimaxObjective_eq_ite (As h0 : ℝ → ι → ℂ)
    (DF DG : Set (ℝ → Matrix ι ι ℂ)) [DecidablePred (· ∈ DF ×ˢ DG)]
    (p : (ℝ → Matrix ι ι ℂ) × (ℝ → Matrix ι ι ℂ)) :
    minimaxObjective As h0 DF DG p =
      if p ∈ DF ×ˢ DG then ((-mseFunctional As h0 p.1 p.2 : ℝ) : EReal) else ⊤ := by
  rw [minimaxObjective_apply]
  by_cases hp : p ∈ DF ×ˢ DG
  · simp [hp, hp.1, hp.2]
  · simp only [hp, ite_false, ite_eq_right_iff, and_imp]
    intro h1 h2
    exact False.elim (hp ⟨h1, h2⟩)

/-- Characterization of subdifferential optimality $0 \in \partial \Delta_D(F^0, G^0)$
(`\label{8}`): for $(F^0, G^0) \in D_F \times D_G$, zero is a subgradient of $\Delta_D$ at
$(F^0, G^0)$ if and only if $(F^0, G^0)$ maximizes $\Delta(h^0; F, G)$ over $D_F \times D_G$
(`\label{7}`). -/
theorem zero_mem_subdifferential_iff {F_dual : Type*} [AddCommMonoid F_dual] [Module ℝ F_dual]
    (B : ((ℝ → Matrix ι ι ℂ) × (ℝ → Matrix ι ι ℂ)) →ₗ[ℝ] F_dual →ₗ[ℝ] ℝ)
    {As h0 : ℝ → ι → ℂ} {DF DG : Set (ℝ → Matrix ι ι ℂ)}
    {F0 G0 : ℝ → Matrix ι ι ℂ} (hF0 : F0 ∈ DF) (hG0 : G0 ∈ DG) :
    (0 : F_dual) ∈ TauCeti.subdifferential B (minimaxObjective As h0 DF DG) (F0, G0) ↔
      ∀ F ∈ DF, ∀ G ∈ DG, mseFunctional As h0 F G ≤ mseFunctional As h0 F0 G0 := by
  classical
  have hobj : minimaxObjective As h0 DF DG =
      fun p ↦ if p ∈ DF ×ˢ DG then ((-mseFunctional As h0 p.1 p.2 : ℝ) : EReal) else ⊤ :=
    funext (minimaxObjective_eq_ite As h0 DF DG)
  rw [hobj, TauCeti.mem_subdifferential_ite_iff B (⟨hF0, hG0⟩ : (F0, G0) ∈ DF ×ˢ DG)]
  simp only [map_zero, add_zero, neg_le_neg_iff]
  refine ⟨fun h F hF G hG ↦ h (F, G) ⟨hF, hG⟩, fun h p hp ↦ h p.1 hp.1 p.2 hp.2⟩

/-- **Saddle-point theorem** (Section 3): if $(F^0, G^0) \in D_F \times D_G$ satisfies
$0 \in \partial \Delta_D(F^0, G^0)$ for $h^0 = h(F^0, G^0) \in H_D$ and each $h(F, G)$ minimizes
$h \mapsto \Delta(h; F, G)$ over $H_D$, then $(h^0; F^0, G^0)$ forms a saddle point of
$\Delta(h; F, G)$ on $H_D \times (D_F \times D_G)$:
$$\Delta(h^0; F, G) \le \Delta(h^0; F^0, G^0) \le \Delta(h; F^0, G^0), \quad
\forall h \in H_D,\; \forall F \in D_F,\; \forall G \in D_G.$$ -/
theorem saddle_point_of_subdifferential {s : ℕ} (M N : Fin s → ℝ)
    {F_dual : Type*} [AddCommMonoid F_dual] [Module ℝ F_dual]
    (B : ((ℝ → Matrix ι ι ℂ) × (ℝ → Matrix ι ι ℂ)) →ₗ[ℝ] F_dual →ₗ[ℝ] ℝ)
    {As h0 : ℝ → ι → ℂ} {DF DG : Set (ℝ → Matrix ι ι ℂ)}
    {F0 G0 : ℝ → Matrix ι ι ℂ}
    (hOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (hF0 : F0 ∈ DF) (hG0 : G0 ∈ DG)
    (h0_eq : h0 = hOpt F0 G0)
    (hsub : (0 : F_dual) ∈ TauCeti.subdifferential B (minimaxObjective As h0 DF DG) (F0, G0))
    (hopt_min : ∀ F ∈ DF, ∀ G ∈ DG, ∀ h ∈ commonAdmissibleSubspace M N DF DG,
      mseFunctional As (hOpt F G) F G ≤ mseFunctional As h F G) :
    ∀ h ∈ commonAdmissibleSubspace M N DF DG, ∀ F ∈ DF, ∀ G ∈ DG,
      mseFunctional As h0 F G ≤ mseFunctional As h0 F0 G0 ∧
        mseFunctional As h0 F0 G0 ≤ mseFunctional As h F0 G0 := by
  have hmax := (zero_mem_subdifferential_iff B hF0 hG0).mp hsub
  intro h hh F hF G hG
  refine ⟨hmax F hF G hG, ?_⟩
  rw [h0_eq]
  exact hopt_min F0 hF0 G0 hG0 h hh

/-- **Lemma 3.2** (`\label{8}`): if $(F^0, G^0) \in D_F \times D_G$ solves the unconstrained
subdifferential optimality problem $0 \in \partial \Delta_D(F^0, G^0)$ for
$h^0 = h(F^0, G^0) \in H_D$ and each $h(F, G)$ minimizes $h \mapsto \Delta(h; F, G)$ over $H_D$,
then $(F^0, G^0)$ are least favorable in $D = D_F \times D_G$ and $h^0 = h(F^0, G^0)$ is
minimax-robust on $D$. -/
theorem lemma_subdifferential_minimax {s : ℕ} (M N : Fin s → ℝ)
    {F_dual : Type*} [AddCommMonoid F_dual] [Module ℝ F_dual]
    (B : ((ℝ → Matrix ι ι ℂ) × (ℝ → Matrix ι ι ℂ)) →ₗ[ℝ] F_dual →ₗ[ℝ] ℝ)
    {As h0 : ℝ → ι → ℂ} {DF DG : Set (ℝ → Matrix ι ι ℂ)}
    {F0 G0 : ℝ → Matrix ι ι ℂ}
    (hOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (hF0 : F0 ∈ DF) (hG0 : G0 ∈ DG)
    (h0_eq : h0 = hOpt F0 G0)
    (h0_adm : h0 ∈ commonAdmissibleSubspace M N DF DG)
    (hsub : (0 : F_dual) ∈ TauCeti.subdifferential B (minimaxObjective As h0 DF DG) (F0, G0))
    (hopt_min : ∀ F ∈ DF, ∀ G ∈ DG, ∀ h ∈ commonAdmissibleSubspace M N DF DG,
      mseFunctional As (hOpt F G) F G ≤ mseFunctional As h F G) :
    IsLeastFavorable As hOpt DF DG F0 G0 ∧
      IsMinimaxRobust M N As DF DG h0 := by
  have hsaddle := saddle_point_of_subdifferential M N B hOpt hF0 hG0 h0_eq hsub hopt_min
  rw [isLeastFavorable_iff, isMinimaxRobust_iff]
  refine ⟨⟨hF0, hG0, fun F hF G hG ↦ ?_⟩, ⟨h0_adm, fun h hh C hC F hF G hG ↦ ?_⟩⟩
  · calc
      mseFunctional As (hOpt F G) F G
        ≤ mseFunctional As h0 F G := hopt_min F hF G hG h0 h0_adm
      _ ≤ mseFunctional As h0 F0 G0 := (hsaddle h0 h0_adm F hF G hG).1
      _ = mseFunctional As (hOpt F0 G0) F0 G0 := by rw [h0_eq]
  · calc
      mseFunctional As h0 F G
        ≤ mseFunctional As h0 F0 G0 := (hsaddle h hh F hF G hG).1
      _ ≤ mseFunctional As h F0 G0 := (hsaddle h hh F hF G hG).2
      _ ≤ C := hC F0 hF0 G0 hG0

/-- **KKT-to-subdifferential bridge**: if $(F^0, G^0) \in D_F \times D_G$ has invertible sum
$F^0(\lambda) + G^0(\lambda)$ and matrix multipliers $M_F, M_G$ satisfy the congruence identities
$(F^0 + G^0)\mathrm{rankOneMatrix}(\overline{A_s - h^0})(F^0 + G^0) = (F^0 + G^0) M_F (F^0 + G^0)$
and $(F^0 + G^0)\mathrm{rankOneMatrix}(\overline{h^0})(F^0 + G^0) = (F^0 + G^0) M_G (F^0 + G^0)$
together with the trace-integral maximality inequalities on $D_F$ and $D_G$, then
$0 \in \partial \Delta_D(F^0, G^0)$. -/
theorem zero_mem_subdifferential_of_kkt_trace_bound [DecidableEq ι]
    {F_dual : Type*} [AddCommMonoid F_dual] [Module ℝ F_dual]
    (B : ((ℝ → Matrix ι ι ℂ) × (ℝ → Matrix ι ι ℂ)) →ₗ[ℝ] F_dual →ₗ[ℝ] ℝ)
    {As h0 : ℝ → ι → ℂ} {DF DG : Set (ℝ → Matrix ι ι ℂ)}
    {F0 G0 : ℝ → Matrix ι ι ℂ} (MF MG : ℝ → Matrix ι ι ℂ)
    (hF0 : F0 ∈ DF) (hG0 : G0 ∈ DG)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam + G0 lam))
    (hMF : ∀ lam : ℝ,
      (F0 lam + G0 lam) * rankOneMatrix (star (As lam - h0 lam)) * (F0 lam + G0 lam) =
        (F0 lam + G0 lam) * MF lam * (F0 lam + G0 lam))
    (hMG : ∀ lam : ℝ,
      (F0 lam + G0 lam) * rankOneMatrix (star (h0 lam)) * (F0 lam + G0 lam) =
        (F0 lam + G0 lam) * MG lam * (F0 lam + G0 lam))
    (hboundF : ∀ F ∈ DF,
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (MF lam * F lam)).re) ≤
        ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (MF lam * F0 lam)).re))
    (hboundG : ∀ G ∈ DG,
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (MG lam * G lam)).re) ≤
        ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (MG lam * G0 lam)).re)) :
    (0 : F_dual) ∈ TauCeti.subdifferential B (minimaxObjective As h0 DF DG) (F0, G0) := by
  rw [zero_mem_subdifferential_iff B hF0 hG0]
  intro F hF G hG
  rw [mseFunctional_eq_trace_integral_of_sandwich As h0 F0 G0 MF MG F G hu hMF hMG,
    mseFunctional_eq_trace_integral_of_sandwich As h0 F0 G0 MF MG F0 G0 hu hMF hMG]
  exact add_le_add (hboundF F hF) (hboundG G hG)

/-- Specialized KKT-to-subdifferential bridge for $h^0 = h(F^0, G^0)$ when the KKT equations
directly match $\mathrm{rankOneMatrix}(\overline{G^{0\top} A_s + C_s^0})$ and
$\mathrm{rankOneMatrix}(\overline{F^{0\top} A_s - C_s^0})$. -/
theorem zero_mem_subdifferential_of_optimal_kkt [DecidableEq ι]
    {F_dual : Type*} [AddCommMonoid F_dual] [Module ℝ F_dual]
    (B : ((ℝ → Matrix ι ι ℂ) × (ℝ → Matrix ι ι ℂ)) →ₗ[ℝ] F_dual →ₗ[ℝ] ℝ)
    {As Cs0 : ℝ → ι → ℂ} {DF DG : Set (ℝ → Matrix ι ι ℂ)}
    {F0 G0 : ℝ → Matrix ι ι ℂ} (MF MG : ℝ → Matrix ι ι ℂ)
    (hF0 : F0 ∈ DF) (hG0 : G0 ∈ DG)
    (hHermF : ∀ lam : ℝ, (F0 lam).IsHermitian)
    (hHermG : ∀ lam : ℝ, (G0 lam).IsHermitian)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam + G0 lam))
    (hKKT_F : ∀ lam : ℝ,
      (F0 lam + G0 lam) * MF lam * (F0 lam + G0 lam) =
        rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)))
    (hKKT_G : ∀ lam : ℝ,
      (F0 lam + G0 lam) * MG lam * (F0 lam + G0 lam) =
        rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)))
    (hboundF : ∀ F ∈ DF,
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (MF lam * F lam)).re) ≤
        ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (MF lam * F0 lam)).re))
    (hboundG : ∀ G ∈ DG,
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (MG lam * G lam)).re) ≤
        ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (MG lam * G0 lam)).re)) :
    (0 : F_dual) ∈ TauCeti.subdifferential B
      (minimaxObjective As (optimalSpectralChar As Cs0 F0 G0) DF DG) (F0, G0) := by
  refine zero_mem_subdifferential_of_kkt_trace_bound B MF MG hF0 hG0 hu
    (fun lam ↦ ?_) (fun lam ↦ ?_) hboundF hboundG
  · exact (sandwich_rankOneMatrix_sub_optimalSpectralChar As Cs0 F0 G0 lam
      (hHermF lam) (hHermG lam) (hu lam)).trans (hKKT_F lam).symm
  · exact (sandwich_rankOneMatrix_optimalSpectralChar As Cs0 F0 G0 lam
      (hHermF lam) (hHermG lam) (hu lam)).trans (hKKT_G lam).symm

/-- Noiseless ($G = 0$) KKT-to-subdifferential optimality bridge for $F^0 \in D_F$ with
$h^0 = h(F^0)$ (`noiselessOptimalSpectralChar`, `\label{spchar2}`). -/
theorem zero_mem_subdifferential_noiseless_of_kkt [DecidableEq ι]
    {F_dual : Type*} [AddCommMonoid F_dual] [Module ℝ F_dual]
    (B : ((ℝ → Matrix ι ι ℂ) × (ℝ → Matrix ι ι ℂ)) →ₗ[ℝ] F_dual →ₗ[ℝ] ℝ)
    {As Cs0 : ℝ → ι → ℂ} {DF : Set (ℝ → Matrix ι ι ℂ)}
    {F0 : ℝ → Matrix ι ι ℂ} (MF : ℝ → Matrix ι ι ℂ)
    (hF0 : F0 ∈ DF)
    (hHermF : ∀ lam : ℝ, (F0 lam).IsHermitian)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam))
    (hKKT_F : ∀ lam : ℝ, F0 lam * MF lam * F0 lam = rankOneMatrix (star (Cs0 lam)))
    (hboundF : ∀ F ∈ DF,
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (MF lam * F lam)).re) ≤
        ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (MF lam * F0 lam)).re)) :
    (0 : F_dual) ∈ TauCeti.subdifferential B
      (minimaxObjective As (noiselessOptimalSpectralChar As Cs0 F0) DF
        {(0 : ℝ → Matrix ι ι ℂ)}) (F0, 0) := by
  let h0 := noiselessOptimalSpectralChar As Cs0 F0
  let MG : ℝ → Matrix ι ι ℂ := fun lam ↦ rankOneMatrix (star (h0 lam))
  have hG0 : (0 : ℝ → Matrix ι ι ℂ) ∈ ({(0 : ℝ → Matrix ι ι ℂ)} : Set (ℝ → Matrix ι ι ℂ)) :=
    Set.mem_singleton _
  refine zero_mem_subdifferential_of_kkt_trace_bound B MF MG hF0 hG0
    (fun lam ↦ by simpa using hu lam) (fun lam ↦ ?_) (fun _ ↦ rfl) hboundF (fun G hG ↦ ?_)
  · simp only [Pi.zero_apply, add_zero]
    exact (sandwich_rankOneMatrix_sub_noiselessOptimalSpectralChar As Cs0 F0 lam
      (hHermF lam) (hu lam)).trans (hKKT_F lam).symm
  · rw [Set.mem_singleton_iff.mp hG]

end LeastFavorableAndMinimax

end Papers.arxiv_2511_07240
