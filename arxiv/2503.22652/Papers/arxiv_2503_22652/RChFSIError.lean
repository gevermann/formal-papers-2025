module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Kodali, Kartick Ramakrishnan, Phani
   Motamarri, "Residual-based Chebyshev filtered subspace iteration for sparse Hermitian
   eigenvalue problems tolerant to inexact matrix-vector products", arXiv:2503.22652 (v5),
   https://arxiv.org/abs/2503.22652. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.22652/README.md.
-/

public import Papers.arxiv_2503_22652.RChFSI

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inexact R-ChFSI Error Accumulation and Single-Step Convergence

Formalizes the inexact subspace error accumulation theorem (`thm:dkboundGen`), uniform and
floating-point specializations, and the repaired sufficient-decrease convergence theorem for
residual-based Chebyshev filtered subspace iteration (`arXiv:2503.22652v5`):

1. **Constructive R-ChFSI error bounds (`rChFSIErrEta`, `rChFSIErrEtaTilde`, `dkboundGen`)**:
   proves $\|\underline{Y}_k - Y_k\| \le (\gamma_m \eta_k + \zeta \tilde{\eta}_k)
   \|H X - X \Lambda\|$ proportional to the generalized eigenresidual $\|H X - X \Lambda\|$.
2. **Uniform and floating-point R-ChFSI bounds (`rChFSIErrEtaUnif`, `rChFSIErrEtaTildeUnif`,
   `dkboundGen_le_unif`, `dkboundGen_flMatMul`, `dkboundGen_flGaussMatMul`,
   `dkboundGen_flMatMul_unif`, `dkboundGen_flGaussMatMul_unif`)**: bounds the error constants
   independently of $(D, \otimes, \gamma_m, X, \Lambda)$ when $\|B\| \|D^{-1} - B^{-1}\| \le 1 / 2$,
   $0 \le \gamma_m \le 1$, $X^\dagger B X = I$, and $\Lambda = X^\dagger A X$, and instantiates
   `FloatingPoint.flMatMul` and `FloatingPoint.flGaussMatMul`.
3. **Repaired sufficient-decrease theorem (`rChFSI_sufficient_decrease`)**: combines `dkboundGen`,
   `twoNormBound`, and `apprxConv` to prove strict subspace-angle decrease under the metric- and
   $\zeta$-complete contraction condition.

## Main declarations

* `Papers.«arxiv-2503.22652».rChFSIErrEta`, `Papers.«arxiv-2503.22652».rChFSIErrEtaTilde`,
  `Papers.«arxiv-2503.22652».rChFSIErrEta_nonneg`,
  `Papers.«arxiv-2503.22652».rChFSIErrEtaTilde_nonneg`, `Papers.«arxiv-2503.22652».dkboundGen`.
* `Papers.«arxiv-2503.22652».rChFSIErrEtaUnif`,
  `Papers.«arxiv-2503.22652».rChFSIErrEtaTildeUnif`,
  `Papers.«arxiv-2503.22652».rChFSIErrEta_le_unif`,
  `Papers.«arxiv-2503.22652».rChFSIErrEtaTilde_le_unif`,
  `Papers.«arxiv-2503.22652».dkboundGen_le_unif`.
* `Papers.«arxiv-2503.22652».dkboundGen_flMatMul`,
  `Papers.«arxiv-2503.22652».dkboundGen_flGaussMatMul`,
  `Papers.«arxiv-2503.22652».dkboundGen_flMatMul_unif`,
  `Papers.«arxiv-2503.22652».dkboundGen_flGaussMatMul_unif`.
* `Papers.«arxiv-2503.22652».rChFSI_sufficient_decrease`.

## Source correspondence

Section 3.2.2 (Theorem 3.4 `thm:dkboundGen`, Theorem 3.5) and Appendix C
(`prf:dkboundGen`, lines 812–829) of `arXiv:2503.22652v5`:
- Theorem 3.5 in `arXiv:2503.22652v5` states a necessary rather than sufficient condition and omits
  $B^{\pm 1/2}$ metric factors; see `Errata.lean` for the counterexample and
  `rChFSI_sufficient_decrease` for the repaired sufficient condition.
- In Appendix C (`prf:dkboundGen`, lines 819–829):
  - Iterating two approximate multiplications
    $D^{-1} (A \otimes (D^{-1} \otimes \underline{Z}_t))$ yields
    $\gamma_m \|D^{-1}\| (1 + (1 + \gamma_m) \|D^{-1}\| \|D\|) \|A\| \|D^{-1} \underline{Z}_t\|$.
  - Since $Z_t = D (C_t(H) X - X C_t(\Lambda))$ in exact arithmetic,
    $D^{-1} Z_t = C_t(H) X - X C_t(\Lambda)$ is bounded by $f_t \|R\|$ without an extra
    $\|D^{-1} B\|$ factor.
  - Because $f_{j+1}$ and $\|\Lambda_{j+1}\|$ depend on $j + 1$, the inhomogeneous recurrence sum
    retains them inside the summation over $j$ rather than factoring $f_k$ and $\|\Lambda_k\|$
    outside $g_{k-1}^1$.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Matrix ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2503_22652

section Helpers

private lemma isUnit_of_posDef {m : ℕ} {𝕜 : Type*} [RCLike 𝕜] {B : Matrix (Fin m) (Fin m) 𝕜}
    (hB : B.PosDef) : IsUnit B :=
  (Matrix.isUnit_iff_isUnit_det B).2 (isUnit_iff_ne_zero.2 hB.det_pos.ne')

private lemma norm_real_smul_mat {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (r : ℝ)
    (M : Matrix (Fin m) (Fin n) 𝕜) : ‖r • M‖ = |r| * ‖M‖ := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r M, norm_smul, RCLike.norm_ofReal]

private lemma l2_opNorm_pow_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin n) (Fin n) 𝕜) (r : ℕ) : ‖M ^ r‖ ≤ ‖M‖ ^ r := by
  induction r with
  | zero => rw [pow_zero, pow_zero]; exact Matrix.l2_opNorm_one_le
  | succ s ih =>
    rw [pow_succ, pow_succ]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg M))

private lemma mat_four_split {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (P Q A : Matrix (Fin m) (Fin m) 𝕜) (W U V : Matrix (Fin m) (Fin n) 𝕜) :
    P * V - Q * A * W = P * (V - A * U) + P * A * (U - W) + (P - Q) * (A * W) := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel

end Helpers

/-! ### Inexact R-ChFSI error accumulation and single-step convergence -/

section InexactRChFSIError

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Constructive error constant `η_k` multiplying `γ_m ‖H X - X Λ‖` in the inexact R-ChFSI
subspace error bound. -/
def rChFSIErrEta {m n : ℕ} (B A D : Matrix (Fin m) (Fin m) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜)
    (γ_m aLow lamT lamMax : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => let a := chebRecCoeffA aLow lamT lamMax; let b := chebRecCoeffB aLow lamT lamMax
      let c := chebRecCoeffC aLow lamT lamMax
      let c_γ := ‖D⁻¹‖ * (1 + (1 + γ_m) * ‖D⁻¹‖ * ‖D‖)
      let h₀ := (γ_m * c_γ + ‖D⁻¹ - B⁻¹‖) * ‖A‖
      c_γ * ‖A‖ * errRecG0 (ghepOp B A) a b c h₀ r *
        ∑ j ∈ Finset.range r, (|a (j + 1)| / errRecG0 (ghepOp B A) a b c h₀ (j + 1)) *
          rChFSIPolyBound (ghepOp B A) Lam aLow lamT lamMax (j + 1)

/-- Constructive error constant `η̃_k` multiplying `‖D⁻¹ - B⁻¹‖ ‖H X - X Λ‖` in the inexact
R-ChFSI subspace error bound. -/
def rChFSIErrEtaTilde {m n : ℕ} (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (Lam : Matrix (Fin n) (Fin n) 𝕜) (γ_m aLow lamT lamMax : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => let a := chebRecCoeffA aLow lamT lamMax; let b := chebRecCoeffB aLow lamT lamMax
      let c := chebRecCoeffC aLow lamT lamMax
      let h₀ := (γ_m * (‖D⁻¹‖ * (1 + (1 + γ_m) * ‖D⁻¹‖ * ‖D‖)) + ‖D⁻¹ - B⁻¹‖) * ‖A‖
      let g₀ := errRecG0 (ghepOp B A) a b c h₀ r
      g₀ * (|chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax| * ‖B‖) +
        g₀ * ∑ j ∈ Finset.range r, (|a (j + 1)| / errRecG0 (ghepOp B A) a b c h₀ (j + 1)) *
          (‖A‖ * rChFSIPolyBound (ghepOp B A) Lam aLow lamT lamMax (j + 1) +
            ‖B‖ * ‖Polynomial.aeval Lam (scaledChebPoly aLow lamT lamMax (j + 1))‖)

private lemma sum_div_errRecG0_nonneg {m : ℕ} (B A : Matrix (Fin m) (Fin m) 𝕜)
    (aLow lamT lamMax h₀ : ℝ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (r : ℕ) :
    0 ≤ ∑ j ∈ Finset.range r, (|chebRecCoeffA aLow lamT lamMax (j + 1)| /
      errRecG0 (ghepOp B A) (chebRecCoeffA aLow lamT lamMax)
        (chebRecCoeffB aLow lamT lamMax) (chebRecCoeffC aLow lamT lamMax) h₀ (j + 1)) *
      f (j + 1) := Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (div_nonneg (abs_nonneg _) (errRecG0_nonneg _ _ _ _ _ _)) (hf (j + 1))

private lemma sum_div_errRecG0_le {m : ℕ} (B A : Matrix (Fin m) (Fin m) 𝕜)
    (aLow lamT lamMax h₀ : ℝ) (f g : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hfg : ∀ j, f (j + 1) ≤ g (j + 1)) (r : ℕ) :
    ∑ j ∈ Finset.range r, (|chebRecCoeffA aLow lamT lamMax (j + 1)| /
      errRecG0 (ghepOp B A) (chebRecCoeffA aLow lamT lamMax)
        (chebRecCoeffB aLow lamT lamMax) (chebRecCoeffC aLow lamT lamMax) h₀ (j + 1)) *
      f (j + 1) ≤ ∑ j ∈ Finset.range r, |chebRecCoeffA aLow lamT lamMax (j + 1)| * g (j + 1) :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul
    (div_le_self (abs_nonneg _) (one_le_errRecG0 _ _ _ _ _ _)) (hfg j) (hf (j + 1)) (abs_nonneg _)

/-- Nonnegativity of `rChFSIErrEta` when `0 ≤ γ_m`. -/
theorem rChFSIErrEta_nonneg {m n : ℕ} (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (Lam : Matrix (Fin n) (Fin n) 𝕜) {γ_m : ℝ} (hγ : 0 ≤ γ_m) (aLow lamT lamMax : ℝ) (k : ℕ) :
    0 ≤ rChFSIErrEta B A D Lam γ_m aLow lamT lamMax k := by
  cases k with
  | zero => simp [rChFSIErrEta]
  | succ r =>
    dsimp only [rChFSIErrEta]
    let h₀ := (γ_m * (‖D⁻¹‖ * (1 + (1 + γ_m) * ‖D⁻¹‖ * ‖D‖)) + ‖D⁻¹ - B⁻¹‖) * ‖A‖
    have hg₀ := errRecG0_nonneg (ghepOp B A) (chebRecCoeffA aLow lamT lamMax)
      (chebRecCoeffB aLow lamT lamMax) (chebRecCoeffC aLow lamT lamMax) h₀ r
    have hsum := sum_div_errRecG0_nonneg B A aLow lamT lamMax h₀
      (rChFSIPolyBound (ghepOp B A) Lam aLow lamT lamMax)
      (rChFSIPolyBound_nonneg (ghepOp B A) Lam aLow lamT lamMax) r
    positivity

/-- Nonnegativity of `rChFSIErrEtaTilde`. -/
theorem rChFSIErrEtaTilde_nonneg {m n : ℕ} (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (Lam : Matrix (Fin n) (Fin n) 𝕜) (γ_m aLow lamT lamMax : ℝ) (k : ℕ) :
    0 ≤ rChFSIErrEtaTilde B A D Lam γ_m aLow lamT lamMax k := by
  cases k with
  | zero => simp [rChFSIErrEtaTilde]
  | succ r =>
    dsimp only [rChFSIErrEtaTilde]
    let h₀ := (γ_m * (‖D⁻¹‖ * (1 + (1 + γ_m) * ‖D⁻¹‖ * ‖D‖)) + ‖D⁻¹ - B⁻¹‖) * ‖A‖
    have hsum := sum_div_errRecG0_nonneg B A aLow lamT lamMax h₀
      (fun j ↦ ‖A‖ * rChFSIPolyBound (ghepOp B A) Lam aLow lamT lamMax j +
        ‖B‖ * ‖Polynomial.aeval Lam (scaledChebPoly aLow lamT lamMax j)‖)
      (fun j ↦ add_nonneg (mul_nonneg (norm_nonneg _)
        (rChFSIPolyBound_nonneg (ghepOp B A) Lam aLow lamT lamMax j))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))) r
    exact add_nonneg (mul_nonneg (errRecG0_nonneg _ _ _ _ _ _) (by positivity))
      (mul_nonneg (errRecG0_nonneg _ _ _ _ _ _) hsum)

private lemma inexactRChFSI_step_error_le {m n : ℕ} (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    {γ_m : ℝ} (hD : IsUnit D) (hγ : 0 ≤ γ_m)
    (hmul : ∀ (M : Matrix (Fin m) (Fin m) 𝕜) (Y : Matrix (Fin m) (Fin n) 𝕜),
      ‖mulApprox M Y - M * Y‖ ≤ γ_m * ‖M‖ * ‖Y‖)
    (Z R : Matrix (Fin m) (Fin n) 𝕜) (Lam_t : Matrix (Fin n) (Fin n) 𝕜) :
    ‖(D⁻¹ - B⁻¹) * B * R * Lam_t + (D⁻¹ * mulApprox A (mulApprox D⁻¹ Z) - B⁻¹ * A * (D⁻¹ * Z))‖ ≤
      (γ_m * (‖D⁻¹‖ * (1 + (1 + γ_m) * ‖D⁻¹‖ * ‖D‖)) + ‖D⁻¹ - B⁻¹‖) * ‖A‖ * ‖D⁻¹ * Z‖ +
        ‖D⁻¹ - B⁻¹‖ * ‖B‖ * ‖Lam_t‖ * ‖R‖ := by
  have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).1 hD
  have hZ_norm : ‖Z‖ ≤ ‖D‖ * ‖D⁻¹ * Z‖ := by
    conv_lhs => rw [show Z = D * (D⁻¹ * Z) by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv D hD_det, Matrix.one_mul]]
    exact Matrix.l2_opNorm_mul D (D⁻¹ * Z)
  have hUW_norm : ‖mulApprox D⁻¹ Z - D⁻¹ * Z‖ ≤ γ_m * ‖D⁻¹‖ * ‖D‖ * ‖D⁻¹ * Z‖ :=
    (hmul D⁻¹ Z).trans ((mul_le_mul_of_nonneg_left hZ_norm (by positivity)).trans_eq (by ring))
  have hU_norm : ‖mulApprox D⁻¹ Z‖ ≤ (1 + γ_m * ‖D⁻¹‖ * ‖D‖) * ‖D⁻¹ * Z‖ := by
    have htri : ‖mulApprox D⁻¹ Z‖ ≤ ‖mulApprox D⁻¹ Z - D⁻¹ * Z‖ + ‖D⁻¹ * Z‖ := by
      have h := norm_add_le (mulApprox D⁻¹ Z - D⁻¹ * Z) (D⁻¹ * Z); rwa [sub_add_cancel] at h
    exact htri.trans ((add_le_add hUW_norm le_rfl).trans_eq (by ring))
  have ht1 : ‖D⁻¹ * (mulApprox A (mulApprox D⁻¹ Z) - A * mulApprox D⁻¹ Z)‖ ≤
      γ_m * ‖D⁻¹‖ * (1 + γ_m * ‖D⁻¹‖ * ‖D‖) * ‖A‖ * ‖D⁻¹ * Z‖ :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_left ((hmul A _).trans
      (mul_le_mul_of_nonneg_left hU_norm (by positivity))) (norm_nonneg _)).trans_eq (by ring))
  have ht2 : ‖D⁻¹ * A * (mulApprox D⁻¹ Z - D⁻¹ * Z)‖ ≤ γ_m * ‖D⁻¹‖ ^ 2 * ‖D‖ * ‖A‖ * ‖D⁻¹ * Z‖ :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul (Matrix.l2_opNorm_mul _ _) hUW_norm
      (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have ht3 : ‖(D⁻¹ - B⁻¹) * (A * (D⁻¹ * Z))‖ ≤ ‖D⁻¹ - B⁻¹‖ * ‖A‖ * ‖D⁻¹ * Z‖ :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _)
      (norm_nonneg _)).trans_eq (by ring))
  have hprod_le : ‖D⁻¹ * mulApprox A (mulApprox D⁻¹ Z) - B⁻¹ * A * (D⁻¹ * Z)‖ ≤
      (γ_m * (‖D⁻¹‖ * (1 + (1 + γ_m) * ‖D⁻¹‖ * ‖D‖)) + ‖D⁻¹ - B⁻¹‖) * ‖A‖ * ‖D⁻¹ * Z‖ := by
    rw [mat_four_split D⁻¹ B⁻¹ A (D⁻¹ * Z) (mulApprox D⁻¹ Z) (mulApprox A (mulApprox D⁻¹ Z))]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring))
  have hres_le : ‖(D⁻¹ - B⁻¹) * B * R * Lam_t‖ ≤ ‖D⁻¹ - B⁻¹‖ * ‖B‖ * ‖Lam_t‖ * ‖R‖ :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)))
      (norm_nonneg _)).trans_eq (by ring))
  exact (norm_add_le _ _).trans ((add_le_add hres_le hprod_le).trans_eq (add_comm _ _))

private lemma inexactRChFSIIter_sub_chfsiIter_succ {m n : ℕ} (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    {aLow lamT lamMax : ℝ} (hB : IsUnit B) (hD : IsUnit D) (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜) (t : ℕ) (ht : 1 ≤ t) :
    let H := ghepOp B A; let R := H * X - X * Lam
    let Z_in := inexactRChFSIZIter B A D mulApprox aLow lamT lamMax X Lam
    let L := rChFSILamIter Lam aLow lamT lamMax
    let Δ := fun s ↦ inexactRChFSIIter B A D mulApprox aLow lamT lamMax X Lam s -
      chfsiIter H aLow lamT lamMax X s
    let e := fun s ↦ (D⁻¹ - B⁻¹) * B * R * L s +
      (D⁻¹ * mulApprox A (mulApprox D⁻¹ (Z_in s)) - B⁻¹ * A * (D⁻¹ * Z_in s))
    Δ (t + 1) = chebRecCoeffA aLow lamT lamMax t • (H * Δ t) +
      chebRecCoeffB aLow lamT lamMax t • Δ t + chebRecCoeffC aLow lamT lamMax t • Δ (t - 1) +
      chebRecCoeffA aLow lamT lamMax t • e t := by
  cases t with
  | zero => omega
  | succ s =>
    have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 hB
    have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).1 hD
    let H := ghepOp B A; let R := H * X - X * Lam
    let a := chebRecCoeffA aLow lamT lamMax; let b := chebRecCoeffB aLow lamT lamMax
    let c := chebRecCoeffC aLow lamT lamMax; let Z_ex := rChFSIZIter B A D aLow lamT lamMax X Lam
    let Z_in := inexactRChFSIZIter B A D mulApprox aLow lamT lamMax X Lam
    let L := rChFSILamIter Lam aLow lamT lamMax
    let Δ := fun u ↦ inexactRChFSIIter B A D mulApprox aLow lamT lamMax X Lam u -
      chfsiIter H aLow lamT lamMax X u
    have hΔ : ∀ u, Δ u = D⁻¹ * (Z_in u - Z_ex u) := fun u ↦ by
      dsimp only [Δ, H, Z_in, Z_ex]
      rw [inexactRChFSIIter_def, chfsiIter_eq_inv_mul_rChFSIZIter B A D hD h ha X Lam u,
        Matrix.mul_sub]; abel
    change Δ (s + 2) = a (s + 1) • (H * Δ (s + 1)) + b (s + 1) • Δ (s + 1) +
      c (s + 1) • Δ ((s + 1) - 1) + a (s + 1) • ((D⁻¹ - B⁻¹) * B * R * L (s + 1) +
        (D⁻¹ * mulApprox A (mulApprox D⁻¹ (Z_in (s + 1))) - B⁻¹ * A * (D⁻¹ * Z_in (s + 1))))
    rw [Nat.add_sub_cancel, hΔ (s + 2)]
    have hD_H : D⁻¹ * (D * H * D⁻¹ * Z_ex (s + 1)) = H * (D⁻¹ * Z_ex (s + 1)) := by
      calc D⁻¹ * (D * H * D⁻¹ * Z_ex (s + 1)) = (D⁻¹ * D) * H * (D⁻¹ * Z_ex (s + 1)) := by
            simp only [Matrix.mul_assoc]
        _ = H * (D⁻¹ * Z_ex (s + 1)) := by rw [Matrix.nonsing_inv_mul D hD_det, Matrix.one_mul]
    have hD_R : D⁻¹ * (D * R * L (s + 1)) = B⁻¹ * B * R * L (s + 1) := by
      calc D⁻¹ * (D * R * L (s + 1)) = (D⁻¹ * D) * R * L (s + 1) := by
            simp only [Matrix.mul_assoc]
        _ = B⁻¹ * B * R * L (s + 1) := by
            rw [Matrix.nonsing_inv_mul D hD_det, ← Matrix.nonsing_inv_mul B hB_det]
    have htermA : D⁻¹ * mulApprox A (mulApprox D⁻¹ (Z_in (s + 1))) + D⁻¹ * (B * R * L (s + 1)) -
        (D⁻¹ * (D * H * D⁻¹ * Z_ex (s + 1)) + D⁻¹ * (D * R * L (s + 1))) =
        H * Δ (s + 1) + ((D⁻¹ - B⁻¹) * B * R * L (s + 1) +
          (D⁻¹ * mulApprox A (mulApprox D⁻¹ (Z_in (s + 1))) - B⁻¹ * A * (D⁻¹ * Z_in (s + 1)))) := by
      rw [hD_H, hD_R, hΔ (s + 1), (ghepOp_def B A).symm]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    have hZ_in2 : Z_in (s + 2) = a (s + 1) • mulApprox A (mulApprox D⁻¹ (Z_in (s + 1))) +
        b (s + 1) • Z_in (s + 1) + c (s + 1) • Z_in s + a (s + 1) • (B * R * L (s + 1)) :=
      inexactRChFSIZIter_succ_succ B A D mulApprox aLow lamT lamMax X Lam s
    have hZ_ex2 : Z_ex (s + 2) = a (s + 1) • (D * H * D⁻¹ * Z_ex (s + 1)) +
        b (s + 1) • Z_ex (s + 1) + c (s + 1) • Z_ex s + a (s + 1) • (D * R * L (s + 1)) :=
      rChFSIZIter_succ_succ B A D aLow lamT lamMax X Lam s
    rw [hZ_in2, hZ_ex2]; simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul]
    calc a (s + 1) • (D⁻¹ * mulApprox A (mulApprox D⁻¹ (Z_in (s + 1)))) +
          b (s + 1) • (D⁻¹ * Z_in (s + 1)) + c (s + 1) • (D⁻¹ * Z_in s) +
          a (s + 1) • (D⁻¹ * (B * R * L (s + 1))) -
        (a (s + 1) • (D⁻¹ * (D * H * D⁻¹ * Z_ex (s + 1))) +
          b (s + 1) • (D⁻¹ * Z_ex (s + 1)) + c (s + 1) • (D⁻¹ * Z_ex s) +
          a (s + 1) • (D⁻¹ * (D * R * L (s + 1))))
      _ = a (s + 1) • (D⁻¹ * mulApprox A (mulApprox D⁻¹ (Z_in (s + 1))) +
            D⁻¹ * (B * R * L (s + 1)) -
            (D⁻¹ * (D * H * D⁻¹ * Z_ex (s + 1)) + D⁻¹ * (D * R * L (s + 1)))) +
          b (s + 1) • (D⁻¹ * Z_in (s + 1) - D⁻¹ * Z_ex (s + 1)) +
          c (s + 1) • (D⁻¹ * Z_in s - D⁻¹ * Z_ex s) := by simp only [smul_add, smul_sub]; abel
      _ = _ := by rw [htermA, ← Matrix.mul_sub, ← Matrix.mul_sub, ← hΔ (s + 1), ← hΔ s, smul_add]
                  abel

/-- **Inexact R-ChFSI subspace error bound**: when `IsUnit B`, `IsUnit D`, `lamT < lamMax`,
`aLow ≤ lamT`, `0 ≤ γ_m`, and `‖mulApprox M Y - M * Y‖ ≤ γ_m * ‖M‖ * ‖Y‖`, the inexact R-ChFSI
error `Δ_k = inexactRChFSIIter ... k - chfsiIter ... k` satisfies
`‖Δ_k‖ ≤ (γ_m * rChFSIErrEta ... k + ‖D⁻¹ - B⁻¹‖ * rChFSIErrEtaTilde ... k) * ‖ghepOp B A * X -
X * Lam‖` for every `k : ℕ`. -/
theorem dkboundGen {m n : ℕ} (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    {aLow lamT lamMax γ_m : ℝ} (hB : IsUnit B) (hD : IsUnit D)
    (h : lamT < lamMax) (ha : aLow ≤ lamT) (hγ : 0 ≤ γ_m)
    (hmul : ∀ (M : Matrix (Fin m) (Fin m) 𝕜) (Y : Matrix (Fin m) (Fin n) 𝕜),
      ‖mulApprox M Y - M * Y‖ ≤ γ_m * ‖M‖ * ‖Y‖)
    (X : Matrix (Fin m) (Fin n) 𝕜) (Lam : Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) :
    ‖inexactRChFSIIter B A D mulApprox aLow lamT lamMax X Lam k -
        chfsiIter (ghepOp B A) aLow lamT lamMax X k‖ ≤
      (γ_m * rChFSIErrEta B A D Lam γ_m aLow lamT lamMax k +
        ‖D⁻¹ - B⁻¹‖ * rChFSIErrEtaTilde B A D Lam γ_m aLow lamT lamMax k) *
        ‖ghepOp B A * X - X * Lam‖ := by
  cases k with
  | zero => simp [rChFSIErrEta, rChFSIErrEtaTilde]
  | succ r =>
    have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 hB
    have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).1 hD
    let H := ghepOp B A; let R := H * X - X * Lam
    let Z_ex := rChFSIZIter B A D aLow lamT lamMax X Lam
    let Z_in := inexactRChFSIZIter B A D mulApprox aLow lamT lamMax X Lam
    let L := rChFSILamIter Lam aLow lamT lamMax
    let Δ := fun t ↦ inexactRChFSIIter B A D mulApprox aLow lamT lamMax X Lam t -
      chfsiIter H aLow lamT lamMax X t
    have hΔ_eq : ∀ t, Δ t = D⁻¹ * (Z_in t - Z_ex t) := fun t ↦ by
      dsimp only [Δ, H, Z_in, Z_ex]
      rw [inexactRChFSIIter_def, chfsiIter_eq_inv_mul_rChFSIZIter B A D hD h ha X Lam t,
        Matrix.mul_sub]; abel
    let a := chebRecCoeffA aLow lamT lamMax; let b := chebRecCoeffB aLow lamT lamMax
    let c := chebRecCoeffC aLow lamT lamMax; let e := fun t ↦ (D⁻¹ - B⁻¹) * B * R * L t +
      (D⁻¹ * mulApprox A (mulApprox D⁻¹ (Z_in t)) - B⁻¹ * A * (D⁻¹ * Z_in t))
    have hrec : ∀ t, 1 ≤ t →
        Δ (t + 1) = a t • (H * Δ t) + b t • Δ t + c t • Δ (t - 1) + a t • e t :=
      inexactRChFSIIter_sub_chfsiIter_succ B A D mulApprox hB hD h ha X Lam
    have hΔ0 : ‖Δ 0‖ = 0 := by simp [Δ]
    have hΔ1 : ‖Δ 1‖ ≤
        ‖D⁻¹ - B⁻¹‖ * (|chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax| * ‖B‖) * ‖R‖ := by
      have hΔ1_eq : Δ 1 =
          (chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax) • ((D⁻¹ - B⁻¹) * B * R) := by
        rw [hΔ_eq 1]; dsimp only [Z_in, Z_ex, R, H]
        rw [inexactRChFSIZIter_one, rChFSIZIter_one, ← smul_sub, Matrix.mul_smul]; congr 1
        rw [Matrix.mul_sub, ← Matrix.mul_assoc D⁻¹ B _, ← Matrix.mul_assoc D⁻¹ D _,
          Matrix.nonsing_inv_mul D hD_det, ← Matrix.nonsing_inv_mul B hB_det,
          ← Matrix.sub_mul, ← Matrix.sub_mul]
      rw [hΔ1_eq, norm_real_smul_mat]
      exact (mul_le_mul_of_nonneg_left ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)))
        (abs_nonneg _)).trans_eq (by ring)
    let c_γ : ℝ := ‖D⁻¹‖ * (1 + (1 + γ_m) * ‖D⁻¹‖ * ‖D‖)
    let h₀ : ℝ := (γ_m * c_γ + ‖D⁻¹ - B⁻¹‖) * ‖A‖
    let h₁ : ℕ → ℝ := fun t ↦ (γ_m * (c_γ * ‖A‖ * rChFSIPolyBound H Lam aLow lamT lamMax t) +
        ‖D⁻¹ - B⁻¹‖ * (‖A‖ * rChFSIPolyBound H Lam aLow lamT lamMax t +
          ‖B‖ * ‖Polynomial.aeval Lam (scaledChebPoly aLow lamT lamMax t)‖)) * ‖R‖
    have hc_nn : 0 ≤ c_γ := by positivity
    have hh₀ : 0 ≤ h₀ := by positivity
    have hh₁ : ∀ t, 1 ≤ t → 0 ≤ h₁ t := fun t _ ↦ by
      have hf := rChFSIPolyBound_nonneg H Lam aLow lamT lamMax t; positivity
    have he : ∀ t, 1 ≤ t → ‖e t‖ ≤ h₀ * ‖Δ t‖ + h₁ t := fun t _ ↦ by
      have hW_le : ‖D⁻¹ * Z_in t‖ ≤ ‖Δ t‖ + rChFSIPolyBound H Lam aLow lamT lamMax t * ‖R‖ := by
        have hZex_le : ‖D⁻¹ * Z_ex t‖ ≤ rChFSIPolyBound H Lam aLow lamT lamMax t * ‖R‖ := by
          have hDinv_Zex : D⁻¹ * Z_ex t =
              Polynomial.aeval H (scaledChebPoly aLow lamT lamMax t) * X -
                X * Polynomial.aeval Lam (scaledChebPoly aLow lamT lamMax t) := by
            dsimp only [Z_ex, H]
            rw [rChFSIZIter_eq_weightedResidual B A D hD h ha X Lam t, weightedResidual_def,
              ← Matrix.mul_assoc, Matrix.nonsing_inv_mul D hD_det, Matrix.one_mul,
              chfsiIter_eq_aeval (ghepOp B A) h ha X t]
          rw [hDinv_Zex]; exact rkbound H aLow lamT lamMax X Lam t
        exact ((show D⁻¹ * Z_in t = Δ t + D⁻¹ * Z_ex t by
          rw [hΔ_eq t, ← Matrix.mul_add, sub_add_cancel]) ▸ norm_add_le _ _).trans
          (add_le_add le_rfl hZex_le)
      calc ‖e t‖ ≤ h₀ * ‖D⁻¹ * Z_in t‖ + ‖D⁻¹ - B⁻¹‖ * ‖B‖ * ‖L t‖ * ‖R‖ :=
            inexactRChFSI_step_error_le B A D mulApprox hD hγ hmul (Z_in t) R (L t)
        _ ≤ h₀ * (‖Δ t‖ + rChFSIPolyBound H Lam aLow lamT lamMax t * ‖R‖) + ‖D⁻¹ - B⁻¹‖ * ‖B‖ *
                ‖Polynomial.aeval Lam (scaledChebPoly aLow lamT lamMax t)‖ * ‖R‖ := by
            rw [show ‖L t‖ = ‖Polynomial.aeval Lam (scaledChebPoly aLow lamT lamMax t)‖ by
              dsimp only [L]; rw [rChFSILamIter_eq_aeval Lam h ha t]]
            exact add_le_add (mul_le_mul_of_nonneg_left hW_le hh₀) le_rfl
        _ = h₀ * ‖Δ t‖ + h₁ t := by dsimp only [h₀, h₁]; ring
    have hrec_le := norm_errRec_le hrec he hh₁ r; let sumF := ∑ j ∈ Finset.range r,
      (|a (j + 1)| / errRecG0 H a b c h₀ (j + 1)) * rChFSIPolyBound H Lam aLow lamT lamMax (j + 1)
    let sumT := ∑ j ∈ Finset.range r, (|a (j + 1)| / errRecG0 H a b c h₀ (j + 1)) *
        (‖A‖ * rChFSIPolyBound H Lam aLow lamT lamMax (j + 1) +
          ‖B‖ * ‖Polynomial.aeval Lam (scaledChebPoly aLow lamT lamMax (j + 1))‖)
    have hsum_eq : ∑ j ∈ Finset.range r,
        (|a (j + 1)| / errRecG0 H a b c h₀ (j + 1)) * h₁ (j + 1) =
        (γ_m * (c_γ * ‖A‖ * sumF) + ‖D⁻¹ - B⁻¹‖ * sumT) * ‖R‖ := by
      dsimp only [h₁, sumF, sumT]; simp_rw [← mul_assoc]; rw [← Finset.sum_mul]; congr 1
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hΔ0, zero_add, hsum_eq] at hrec_le; dsimp only [rChFSIErrEta, rChFSIErrEtaTilde]
    have hring : errRecG0 H a b c h₀ r *
        (‖D⁻¹ - B⁻¹‖ * (|chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax| * ‖B‖) * ‖R‖ +
          (γ_m * (c_γ * ‖A‖ * sumF) + ‖D⁻¹ - B⁻¹‖ * sumT) * ‖R‖) =
        (γ_m * (c_γ * ‖A‖ * errRecG0 H a b c h₀ r * sumF) + ‖D⁻¹ - B⁻¹‖ * (errRecG0 H a b c h₀ r *
            (|chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax| * ‖B‖) +
            errRecG0 H a b c h₀ r * sumT)) * ‖R‖ := by ring
    exact hrec_le.trans ((mul_le_mul_of_nonneg_left (add_le_add hΔ1 le_rfl)
      (errRecG0_nonneg H a b c h₀ r)).trans_eq hring)

private lemma norm_inv_sub_and_norm_inv_le_of_close {m : ℕ} {B D : Matrix (Fin m) (Fin m) 𝕜}
    (hB : IsUnit B) (hclose : ‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2) :
    ‖D⁻¹ - B⁻¹‖ ≤ (1 / 2) * ‖B⁻¹‖ ∧ ‖D⁻¹‖ ≤ (3 / 2) * ‖B⁻¹‖ := by
  by_cases hm : 0 < m
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hcond : 1 ≤ ‖B‖ * ‖B⁻¹‖ := by
      simpa only [Matrix.l2CondNumber_def] using Matrix.one_le_l2CondNumber hB
    have hB_pos : 0 < ‖B‖ := by
      by_contra hle; rw [le_antisymm (not_lt.mp hle) (norm_nonneg B), zero_mul] at hcond; linarith
    have hzeta : ‖D⁻¹ - B⁻¹‖ ≤ (1 / 2) * ‖B⁻¹‖ :=
      ((le_div_iff₀' hB_pos).2 hclose).trans_eq (div_eq_mul_inv _ _) |>.trans
        (mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀' hB_pos).2 hcond) (by norm_num))
    have hDinv : ‖D⁻¹‖ ≤ (3 / 2) * ‖B⁻¹‖ := by
      have htri : ‖B⁻¹ + (D⁻¹ - B⁻¹)‖ ≤ ‖B⁻¹‖ + ‖D⁻¹ - B⁻¹‖ := norm_add_le B⁻¹ (D⁻¹ - B⁻¹)
      rw [add_sub_cancel] at htri; linarith
    exact ⟨hzeta, hDinv⟩
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm; subst hm0
    have h0 : ∀ M : Matrix (Fin 0) (Fin 0) 𝕜, ‖M‖ = 0 := fun M ↦ by
      rw [Matrix.l2_opNorm_def]
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v ↦ ?_) (norm_nonneg _)
      have hv : v = 0 := by ext i; exact Fin.elim0 i
      rw [hv, map_zero, norm_zero, zero_mul]
    rw [h0 (D⁻¹ - B⁻¹), h0 B⁻¹, h0 D⁻¹]; norm_num

private lemma errRecG0_mono_h0 {m : ℕ} (H : Matrix (Fin m) (Fin m) 𝕜) (a b c : ℕ → ℝ)
    {h₀ h₀' : ℝ} (hh₀ : 0 ≤ h₀) (hle : h₀ ≤ h₀') (k : ℕ) :
    errRecG0 H a b c h₀ k ≤ errRecG0 H a b c h₀' k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [errRecG0_succ, errRecG0_succ]
    have hstep : ‖errRecStepMat H (a (k + 1)) (b (k + 1)) (c (k + 1)) h₀‖ ≤
        ‖errRecStepMat H (a (k + 1)) (b (k + 1)) (c (k + 1)) h₀'‖ := by
      refine l2_opNorm_mono_of_entryAbs_le fun i j ↦ ?_
      rw [Matrix.entryAbs_apply, errRecStepMat_def, errRecStepMat_def]
      fin_cases i <;> fin_cases j
      · change |(|a (k + 1)| * ‖H‖ + |b (k + 1)| + |a (k + 1)| * h₀)| ≤
          |a (k + 1)| * ‖H‖ + |b (k + 1)| + |a (k + 1)| * h₀'
        rw [abs_of_nonneg (by positivity)]; gcongr
      · simp
      · simp
      · simp
    exact mul_le_mul hstep ih (errRecG0_nonneg H a b c h₀ k) (norm_nonneg _)

private lemma norm_aeval_scaledChebPoly_le {n : ℕ} (Lam : Matrix (Fin n) (Fin n) 𝕜)
    (aLow lamT lamMax : ℝ) (k : ℕ) {r : ℝ} (hr : ‖Lam‖ ≤ r) :
    ‖Polynomial.aeval Lam (scaledChebPoly aLow lamT lamMax k)‖ ≤
      ∑ l ∈ Finset.range (k + 1), |(scaledChebPoly aLow lamT lamMax k).coeff l| * r ^ l := by
  have hdeg : (scaledChebPoly aLow lamT lamMax k).natDegree < k + 1 :=
    Nat.lt_succ_of_le (natDegree_scaledChebPoly_le aLow lamT lamMax k)
  rw [Polynomial.aeval_eq_sum_range' hdeg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_); rw [norm_real_smul_mat]
  exact mul_le_mul_of_nonneg_left
    ((l2_opNorm_pow_le Lam l).trans (pow_le_pow_left₀ (norm_nonneg Lam) hr l)) (abs_nonneg _)

/-- Uniform R-ChFSI error constant `η_k^{\mathrm{unif}}` independent of
`(D, mulApprox, γ_m, X, Lam)`. -/
def rChFSIErrEtaUnif {m : ℕ} (B A : Matrix (Fin m) (Fin m) 𝕜) (aLow lamT lamMax : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => let a := chebRecCoeffA aLow lamT lamMax; let b := chebRecCoeffB aLow lamT lamMax
      let c := chebRecCoeffC aLow lamT lamMax
      let c_u := (3 / 2) * ‖B⁻¹‖ * (1 + 6 * ‖B⁻¹‖ * ‖B‖)
      let h₀_u := (2 + 9 * ‖B⁻¹‖ * ‖B‖) * ‖B⁻¹‖ * ‖A‖
      c_u * ‖A‖ * errRecG0 (ghepOp B A) a b c h₀_u r *
        ∑ j ∈ Finset.range r, |a (j + 1)| * rChFSIPolyBoundUnif B A aLow lamT lamMax (j + 1)

/-- Uniform R-ChFSI error constant `η̃_k^{\mathrm{unif}}` independent of
`(D, mulApprox, γ_m, X, Lam)`. -/
def rChFSIErrEtaTildeUnif {m : ℕ} (B A : Matrix (Fin m) (Fin m) 𝕜) (aLow lamT lamMax : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => let a := chebRecCoeffA aLow lamT lamMax; let b := chebRecCoeffB aLow lamT lamMax
      let c := chebRecCoeffC aLow lamT lamMax
      let h₀_u := (2 + 9 * ‖B⁻¹‖ * ‖B‖) * ‖B⁻¹‖ * ‖A‖
      let g₀_u := errRecG0 (ghepOp B A) a b c h₀_u r
      g₀_u * (|chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax| * ‖B‖) +
        g₀_u * ∑ j ∈ Finset.range r, |a (j + 1)| *
          (‖A‖ * rChFSIPolyBoundUnif B A aLow lamT lamMax (j + 1) +
            ‖B‖ * ∑ l ∈ Finset.range (j + 2),
              |(scaledChebPoly aLow lamT lamMax (j + 1)).coeff l| *
                ‖transformedHermitian B A‖ ^ l)

private lemma rChFSI_close_params_le {m : ℕ} (B A D : Matrix (Fin m) (Fin m) 𝕜)
    {γ_m : ℝ} (hB : IsUnit B) (hD : IsUnit D) (hclose : ‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2)
    (hγ₀ : 0 ≤ γ_m) (hγ₁ : γ_m ≤ 1) (aLow lamT lamMax : ℝ) (r : ℕ) :
    ‖D⁻¹‖ * (1 + (1 + γ_m) * ‖D⁻¹‖ * ‖D‖) ≤ (3 / 2) * ‖B⁻¹‖ * (1 + 6 * ‖B⁻¹‖ * ‖B‖) ∧
      errRecG0 (ghepOp B A) (chebRecCoeffA aLow lamT lamMax) (chebRecCoeffB aLow lamT lamMax)
        (chebRecCoeffC aLow lamT lamMax)
        ((γ_m * (‖D⁻¹‖ * (1 + (1 + γ_m) * ‖D⁻¹‖ * ‖D‖)) + ‖D⁻¹ - B⁻¹‖) * ‖A‖) r ≤
      errRecG0 (ghepOp B A) (chebRecCoeffA aLow lamT lamMax) (chebRecCoeffB aLow lamT lamMax)
        (chebRecCoeffC aLow lamT lamMax) ((2 + 9 * ‖B⁻¹‖ * ‖B‖) * ‖B⁻¹‖ * ‖A‖) r := by
  have hD_norm : ‖D‖ ≤ 2 * ‖B‖ := l2_opNorm_le_two_mul_of_norm_inv_sub_le hB hD hclose
  obtain ⟨hzeta, hDinv⟩ := norm_inv_sub_and_norm_inv_le_of_close hB hclose
  have hc_nn : 0 ≤ ‖D⁻¹‖ * (1 + (1 + γ_m) * ‖D⁻¹‖ * ‖D‖) := by positivity
  have hh₀_nn : 0 ≤ (γ_m * (‖D⁻¹‖ * (1 + (1 + γ_m) * ‖D⁻¹‖ * ‖D‖)) + ‖D⁻¹ - B⁻¹‖) * ‖A‖ := by
    positivity
  have hc_le : ‖D⁻¹‖ * (1 + (1 + γ_m) * ‖D⁻¹‖ * ‖D‖) ≤
      (3 / 2) * ‖B⁻¹‖ * (1 + 6 * ‖B⁻¹‖ * ‖B‖) := by
    have hinner : (1 + γ_m) * ‖D⁻¹‖ * ‖D‖ ≤ 6 * ‖B⁻¹‖ * ‖B‖ := by
      have h1 : (1 + γ_m) * ‖D⁻¹‖ ≤ 2 * ((3 / 2) * ‖B⁻¹‖) := by gcongr; linarith
      exact (mul_le_mul h1 hD_norm (norm_nonneg _) (by positivity)).trans_eq (by ring)
    gcongr
  have hh₀_le : (γ_m * (‖D⁻¹‖ * (1 + (1 + γ_m) * ‖D⁻¹‖ * ‖D‖)) + ‖D⁻¹ - B⁻¹‖) * ‖A‖ ≤
      (2 + 9 * ‖B⁻¹‖ * ‖B‖) * ‖B⁻¹‖ * ‖A‖ := (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul hγ₁ hc_le hc_nn zero_le_one) hzeta) (norm_nonneg _)).trans_eq
      (by ring)
  exact ⟨hc_le, errRecG0_mono_h0 (ghepOp B A) _ _ _ hh₀_nn hh₀_le r⟩

/-- Uniform upper bound `rChFSIErrEta B A D Lam γ_m ... k ≤ rChFSIErrEtaUnif B A ... k`. -/
theorem rChFSIErrEta_le_unif {m n : ℕ} (B A D : Matrix (Fin m) (Fin m) 𝕜)
    {γ_m : ℝ} (hB : B.PosDef) (hD : IsUnit D) (hclose : ‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2)
    (hγ₀ : 0 ≤ γ_m) (hγ₁ : γ_m ≤ 1) {X : Matrix (Fin m) (Fin n) 𝕜} (hX : Xᴴ * B * X = 1)
    {Lam : Matrix (Fin n) (Fin n) 𝕜} (hLam : Lam = Xᴴ * A * X) (aLow lamT lamMax : ℝ) (k : ℕ) :
    rChFSIErrEta B A D Lam γ_m aLow lamT lamMax k ≤ rChFSIErrEtaUnif B A aLow lamT lamMax k := by
  cases k with
  | zero => simp [rChFSIErrEta, rChFSIErrEtaUnif]
  | succ r =>
    obtain ⟨hc_le, hg₀_le⟩ :=
      rChFSI_close_params_le B A D (isUnit_of_posDef hB) hD hclose hγ₀ hγ₁ aLow lamT lamMax r
    dsimp only [rChFSIErrEta, rChFSIErrEtaUnif]
    let h₀ := (γ_m * (‖D⁻¹‖ * (1 + (1 + γ_m) * ‖D⁻¹‖ * ‖D‖)) + ‖D⁻¹ - B⁻¹‖) * ‖A‖
    have hsum_nn := sum_div_errRecG0_nonneg B A aLow lamT lamMax h₀
      (rChFSIPolyBound (ghepOp B A) Lam aLow lamT lamMax)
      (rChFSIPolyBound_nonneg (ghepOp B A) Lam aLow lamT lamMax) r
    have hsum_le := sum_div_errRecG0_le B A aLow lamT lamMax h₀
      (rChFSIPolyBound (ghepOp B A) Lam aLow lamT lamMax)
      (rChFSIPolyBoundUnif B A aLow lamT lamMax)
      (rChFSIPolyBound_nonneg (ghepOp B A) Lam aLow lamT lamMax)
      (fun j ↦ rChFSIPolyBound_le_unif hB hX hLam aLow lamT lamMax (j + 1)) r
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hc_le (norm_nonneg A)) hg₀_le
      (errRecG0_nonneg _ _ _ _ _ _) (by positivity)) hsum_le hsum_nn
      (mul_nonneg (by positivity) (errRecG0_nonneg _ _ _ _ _ _))

/-- Uniform upper bound
`rChFSIErrEtaTilde B A D Lam γ_m ... k ≤ rChFSIErrEtaTildeUnif B A ... k`. -/
theorem rChFSIErrEtaTilde_le_unif {m n : ℕ} (B A D : Matrix (Fin m) (Fin m) 𝕜)
    {γ_m : ℝ} (hB : B.PosDef) (hD : IsUnit D) (hclose : ‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2)
    (hγ₀ : 0 ≤ γ_m) (hγ₁ : γ_m ≤ 1) {X : Matrix (Fin m) (Fin n) 𝕜} (hX : Xᴴ * B * X = 1)
    {Lam : Matrix (Fin n) (Fin n) 𝕜} (hLam : Lam = Xᴴ * A * X) (aLow lamT lamMax : ℝ) (k : ℕ) :
    rChFSIErrEtaTilde B A D Lam γ_m aLow lamT lamMax k ≤
      rChFSIErrEtaTildeUnif B A aLow lamT lamMax k := by
  cases k with
  | zero => simp [rChFSIErrEtaTilde, rChFSIErrEtaTildeUnif]
  | succ r =>
    obtain ⟨_, hg₀_le⟩ :=
      rChFSI_close_params_le B A D (isUnit_of_posDef hB) hD hclose hγ₀ hγ₁ aLow lamT lamMax r
    have hLam_norm : ‖Lam‖ ≤ ‖transformedHermitian B A‖ := by
      rw [hLam]; exact norm_ritzMat_le_transformedHermitian hB hX
    dsimp only [rChFSIErrEtaTilde, rChFSIErrEtaTildeUnif]
    let h₀ := (γ_m * (‖D⁻¹‖ * (1 + (1 + γ_m) * ‖D⁻¹‖ * ‖D‖)) + ‖D⁻¹ - B⁻¹‖) * ‖A‖
    let f : ℕ → ℝ := fun j ↦ ‖A‖ * rChFSIPolyBound (ghepOp B A) Lam aLow lamT lamMax j +
      ‖B‖ * ‖Polynomial.aeval Lam (scaledChebPoly aLow lamT lamMax j)‖
    let g : ℕ → ℝ := fun j ↦ ‖A‖ * rChFSIPolyBoundUnif B A aLow lamT lamMax j +
      ‖B‖ * ∑ l ∈ Finset.range (j + 1),
        |(scaledChebPoly aLow lamT lamMax j).coeff l| * ‖transformedHermitian B A‖ ^ l
    have hf_nn : ∀ j, 0 ≤ f j := fun j ↦ add_nonneg (mul_nonneg (norm_nonneg A)
      (rChFSIPolyBound_nonneg (ghepOp B A) Lam aLow lamT lamMax j))
      (mul_nonneg (norm_nonneg B) (norm_nonneg _))
    have hsum_nn := sum_div_errRecG0_nonneg B A aLow lamT lamMax h₀ f hf_nn r
    have hsum_le := sum_div_errRecG0_le B A aLow lamT lamMax h₀ f g hf_nn
      (fun j ↦ add_le_add (mul_le_mul_of_nonneg_left
          (rChFSIPolyBound_le_unif hB hX hLam aLow lamT lamMax (j + 1)) (norm_nonneg A))
        (mul_le_mul_of_nonneg_left
          (norm_aeval_scaledChebPoly_le Lam aLow lamT lamMax (j + 1) hLam_norm) (norm_nonneg B))) r
    exact add_le_add (mul_le_mul_of_nonneg_right hg₀_le (by positivity))
      (mul_le_mul hg₀_le hsum_le hsum_nn (errRecG0_nonneg _ _ _ _ _ _))

/-- **Uniform inexact R-ChFSI error bound**: when `B.PosDef`, `IsUnit D`, `lamT < lamMax`,
`aLow ≤ lamT`, `‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2`, `0 ≤ γ_m ≤ 1`, `Xᴴ * B * X = 1`, and
`Lam = Xᴴ * A * X`, `dkboundGen` holds with `rChFSIErrEtaUnif` and `rChFSIErrEtaTildeUnif`. -/
theorem dkboundGen_le_unif {m n : ℕ} (B A D : Matrix (Fin m) (Fin m) 𝕜)
    (mulApprox : Matrix (Fin m) (Fin m) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜)
    {aLow lamT lamMax γ_m : ℝ} (hB : B.PosDef) (hD : IsUnit D)
    (h : lamT < lamMax) (ha : aLow ≤ lamT) (hclose : ‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2)
    (hγ₀ : 0 ≤ γ_m) (hγ₁ : γ_m ≤ 1)
    (hmul : ∀ (M : Matrix (Fin m) (Fin m) 𝕜) (Y : Matrix (Fin m) (Fin n) 𝕜),
      ‖mulApprox M Y - M * Y‖ ≤ γ_m * ‖M‖ * ‖Y‖)
    {X : Matrix (Fin m) (Fin n) 𝕜} (hX : Xᴴ * B * X = 1)
    {Lam : Matrix (Fin n) (Fin n) 𝕜} (hLam : Lam = Xᴴ * A * X) (k : ℕ) :
    ‖inexactRChFSIIter B A D mulApprox aLow lamT lamMax X Lam k -
        chfsiIter (ghepOp B A) aLow lamT lamMax X k‖ ≤
      (γ_m * rChFSIErrEtaUnif B A aLow lamT lamMax k +
        ‖D⁻¹ - B⁻¹‖ * rChFSIErrEtaTildeUnif B A aLow lamT lamMax k) *
        ‖ghepOp B A * X - X * Lam‖ :=
  (dkboundGen B A D mulApprox (isUnit_of_posDef hB) hD h ha hγ₀ hmul X Lam k).trans
    (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left
          (rChFSIErrEta_le_unif B A D hB hD hclose hγ₀ hγ₁ hX hLam aLow lamT lamMax k) hγ₀)
        (mul_le_mul_of_nonneg_left
          (rChFSIErrEtaTilde_le_unif B A D hB hD hclose hγ₀ hγ₁ hX hLam aLow lamT lamMax k)
          (norm_nonneg _)))
      (norm_nonneg _))

/-- **Concrete real floating-point R-ChFSI error bound** (`FloatingPoint.flMatMul`):
for rounding schedules `δ, η` bounded by `u` (`0 ≤ u`, `m * u < 1`), `dkboundGen` holds with
`γ_m = m^2 * u / (1 - m * u)`. -/
theorem dkboundGen_flMatMul {m n : ℕ} (B A D : Matrix (Fin m) (Fin m) ℝ)
    (δ η : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin n) ℝ → Fin m → Fin n → Fin m → ℝ)
    {aLow lamT lamMax u : ℝ} (hB : IsUnit B) (hD : IsUnit D) (h : lamT < lamMax)
    (ha : aLow ≤ lamT) (hu : 0 ≤ u) (hmu : (m : ℝ) * u < 1)
    (hδ : ∀ M Y i j l, |δ M Y i j l| ≤ u) (hη : ∀ M Y i j l, |η M Y i j l| ≤ u)
    (X : Matrix (Fin m) (Fin n) ℝ) (Lam : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    let mulApprox := fun M Y ↦ FloatingPoint.flMatMul M Y (δ M Y) (η M Y)
    let γ_m : ℝ := (m : ℝ) ^ 2 * u / (1 - (m : ℝ) * u)
    ‖inexactRChFSIIter B A D mulApprox aLow lamT lamMax X Lam k -
        chfsiIter (ghepOp B A) aLow lamT lamMax X k‖ ≤
      (γ_m * rChFSIErrEta B A D Lam γ_m aLow lamT lamMax k +
        ‖D⁻¹ - B⁻¹‖ * rChFSIErrEtaTilde B A D Lam γ_m aLow lamT lamMax k) *
        ‖ghepOp B A * X - X * Lam‖ := by
  dsimp only; have hden : 0 < 1 - (m : ℝ) * u := sub_pos.mpr hmu
  refine dkboundGen B A D _ hB hD h ha (by positivity) (fun M Y ↦ ?_) X Lam k
  rw [norm_sub_rev]; exact fpErrorMatmul_real M Y (δ M Y) (η M Y) hu hmu (hδ M Y) (hη M Y)

/-- **Concrete complex Gauss-multiplication R-ChFSI error bound** (`FloatingPoint.flGaussMatMul`):
for Gauss rounding schedules `ρ` bounded by `u` (`0 ≤ u`, `(m + 4) * u < 1`), `dkboundGen` holds
with `γ_m = 12 * m * (m + 4) * u / (1 - (m + 4) * u)`. -/
theorem dkboundGen_flGaussMatMul {m n : ℕ} (B A D : Matrix (Fin m) (Fin m) ℂ)
    (ρ : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin n) ℂ →
      FloatingPoint.GaussMatMulRound (Fin m) (Fin n) m)
    {aLow lamT lamMax u : ℝ} (hB : IsUnit B) (hD : IsUnit D) (h : lamT < lamMax)
    (ha : aLow ≤ lamT) (hu : 0 ≤ u) (hmu : ((m + 4 : ℕ) : ℝ) * u < 1)
    (hρ : ∀ M Y, (ρ M Y).BoundedBy u)
    (X : Matrix (Fin m) (Fin n) ℂ) (Lam : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    let mulApprox := fun M Y ↦ FloatingPoint.flGaussMatMul
      (M.map Complex.re) (M.map Complex.im) (Y.map Complex.re) (Y.map Complex.im) (ρ M Y)
    let γ_m : ℝ := 12 * (m : ℝ) * ((m + 4 : ℕ) : ℝ) * u / (1 - ((m + 4 : ℕ) : ℝ) * u)
    ‖inexactRChFSIIter B A D mulApprox aLow lamT lamMax X Lam k -
        chfsiIter (ghepOp B A) aLow lamT lamMax X k‖ ≤
      (γ_m * rChFSIErrEta B A D Lam γ_m aLow lamT lamMax k +
        ‖D⁻¹ - B⁻¹‖ * rChFSIErrEtaTilde B A D Lam γ_m aLow lamT lamMax k) *
        ‖ghepOp B A * X - X * Lam‖ := by
  dsimp only; have hden : 0 < 1 - ((m + 4 : ℕ) : ℝ) * u := sub_pos.mpr hmu
  refine dkboundGen B A D _ hB hD h ha (by positivity) (fun M Y ↦ ?_) X Lam k
  rw [norm_sub_rev]; exact fpErrorMatmul_complex M Y (ρ M Y) hu hmu (hρ M Y)

/-- **Uniform real floating-point R-ChFSI error bound** (`FloatingPoint.flMatMul`). -/
theorem dkboundGen_flMatMul_unif {m n : ℕ} (B A D : Matrix (Fin m) (Fin m) ℝ)
    (δ η : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin n) ℝ → Fin m → Fin n → Fin m → ℝ)
    {aLow lamT lamMax u : ℝ} (hB : B.PosDef) (hD : IsUnit D) (h : lamT < lamMax)
    (ha : aLow ≤ lamT) (hclose : ‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2) (hu : 0 ≤ u) (hmu : (m : ℝ) * u < 1)
    (hγ₁ : (m : ℝ) ^ 2 * u / (1 - (m : ℝ) * u) ≤ 1)
    (hδ : ∀ M Y i j l, |δ M Y i j l| ≤ u) (hη : ∀ M Y i j l, |η M Y i j l| ≤ u)
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : Xᴴ * B * X = 1)
    {Lam : Matrix (Fin n) (Fin n) ℝ} (hLam : Lam = Xᴴ * A * X) (k : ℕ) :
    let mulApprox := fun M Y ↦ FloatingPoint.flMatMul M Y (δ M Y) (η M Y)
    let γ_m : ℝ := (m : ℝ) ^ 2 * u / (1 - (m : ℝ) * u)
    ‖inexactRChFSIIter B A D mulApprox aLow lamT lamMax X Lam k -
        chfsiIter (ghepOp B A) aLow lamT lamMax X k‖ ≤
      (γ_m * rChFSIErrEtaUnif B A aLow lamT lamMax k +
        ‖D⁻¹ - B⁻¹‖ * rChFSIErrEtaTildeUnif B A aLow lamT lamMax k) *
        ‖ghepOp B A * X - X * Lam‖ := by
  dsimp only; have hden : 0 < 1 - (m : ℝ) * u := sub_pos.mpr hmu
  refine dkboundGen_le_unif B A D _ hB hD h ha hclose (by positivity) hγ₁ (fun M Y ↦ ?_)
    hX hLam k
  rw [norm_sub_rev]; exact fpErrorMatmul_real M Y (δ M Y) (η M Y) hu hmu (hδ M Y) (hη M Y)

/-- **Uniform complex Gauss-multiplication R-ChFSI error bound** (`FloatingPoint.flGaussMatMul`). -/
theorem dkboundGen_flGaussMatMul_unif {m n : ℕ} (B A D : Matrix (Fin m) (Fin m) ℂ)
    (ρ : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin n) ℂ →
      FloatingPoint.GaussMatMulRound (Fin m) (Fin n) m)
    {aLow lamT lamMax u : ℝ} (hB : B.PosDef) (hD : IsUnit D) (h : lamT < lamMax)
    (ha : aLow ≤ lamT) (hclose : ‖B‖ * ‖D⁻¹ - B⁻¹‖ ≤ 1 / 2)
    (hu : 0 ≤ u) (hmu : ((m + 4 : ℕ) : ℝ) * u < 1)
    (hγ₁ : 12 * (m : ℝ) * ((m + 4 : ℕ) : ℝ) * u / (1 - ((m + 4 : ℕ) : ℝ) * u) ≤ 1)
    (hρ : ∀ M Y, (ρ M Y).BoundedBy u) {X : Matrix (Fin m) (Fin n) ℂ} (hX : Xᴴ * B * X = 1)
    {Lam : Matrix (Fin n) (Fin n) ℂ} (hLam : Lam = Xᴴ * A * X) (k : ℕ) :
    let mulApprox := fun M Y ↦ FloatingPoint.flGaussMatMul
      (M.map Complex.re) (M.map Complex.im) (Y.map Complex.re) (Y.map Complex.im) (ρ M Y)
    let γ_m : ℝ := 12 * (m : ℝ) * ((m + 4 : ℕ) : ℝ) * u / (1 - ((m + 4 : ℕ) : ℝ) * u)
    ‖inexactRChFSIIter B A D mulApprox aLow lamT lamMax X Lam k -
        chfsiIter (ghepOp B A) aLow lamT lamMax X k‖ ≤
      (γ_m * rChFSIErrEtaUnif B A aLow lamT lamMax k +
        ‖D⁻¹ - B⁻¹‖ * rChFSIErrEtaTildeUnif B A aLow lamT lamMax k) *
        ‖ghepOp B A * X - X * Lam‖ := by
  dsimp only; have hden : 0 < 1 - ((m + 4 : ℕ) : ℝ) * u := sub_pos.mpr hmu
  refine dkboundGen_le_unif B A D _ hB hD h ha hclose (by positivity) hγ₁ (fun M Y ↦ ?_)
    hX hLam k
  rw [norm_sub_rev]; exact fpErrorMatmul_complex M Y (ρ M Y) hu hmu (hρ M Y)

/-- **Sufficient condition for strict angle decrease in inexact R-ChFSI**: combining `dkboundGen`,
`twoNormBound`, and `apprxConv`, if `0 < θ = ∠(Si, S)` and
`2 * (‖CFC.sqrt B‖ * ‖(CFC.sqrt B)⁻¹‖) * ‖transformedHermitian B A‖ *
  (γ_m * η_p + ‖D⁻¹ - B⁻¹‖ * η̃_p) * (1 + tan θ) < |C_p(λ_n)| - |C_p(λ_{n+1})|`,
then the filtered subspace `Snext = range (B^{1/2} \underline{Y}_p)` satisfies
`IsUnit (U₁ᴴ * (B^{1/2} \underline{Y}_p))`, `θ_next < π / 2`, `tan θ_next < tan θ`, and
`θ_next < θ`. -/
theorem rChFSI_sufficient_decrease {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {A B D : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (hD : IsUnit D)
    {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜} {lam : Fin (n + k) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜) (hlam_mono : Monotone lam)
    (hspec : transformedHermitian B A = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ)
    {aLow lamT lamMax γ_m : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (hlamT : lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)) ≤ lamT)
    (hlamMax : ∀ i, lam i ≤ lamMax) (hγ : 0 ≤ γ_m)
    (mulApprox : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜 → Matrix (Fin (n + k)) (Fin n) 𝕜 →
      Matrix (Fin (n + k)) (Fin n) 𝕜)
    (hmul : ∀ (M : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜) (Y : Matrix (Fin (n + k)) (Fin n) 𝕜),
      ‖mulApprox M Y - M * Y‖ ≤ γ_m * ‖M‖ * ‖Y‖)
    (X : Matrix (Fin (n + k)) (Fin n) 𝕜) (hX : Xᴴ * B * X = 1)
    (Lam : Matrix (Fin n) (Fin n) 𝕜) (hLam : Lam = Xᴴ * A * X)
    (hZ₁ : IsUnit ((U.submatrix id (finSumFinEquiv ∘ Sum.inl))ᴴ * (CFC.sqrt B * X))) (p : ℕ)
    (hθ_pos : 0 < (LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))).maxPrincipalAngle
        (LinearMap.range (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inl)))))
    (hsuff : 2 * (‖CFC.sqrt B‖ * ‖(CFC.sqrt B)⁻¹‖) * ‖transformedHermitian B A‖ *
          (γ_m * rChFSIErrEta B A D Lam γ_m aLow lamT lamMax p +
            ‖D⁻¹ - B⁻¹‖ * rChFSIErrEtaTilde B A D Lam γ_m aLow lamT lamMax p) * (1 + Real.tan
            ((LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))).maxPrincipalAngle
              (LinearMap.range
                (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inl)))))) <
        |(scaledChebPoly aLow lamT lamMax p).eval
            (lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)))| -
          |(scaledChebPoly aLow lamT lamMax p).eval (lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)))|) :
    let U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
    let S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
      LinearMap.range (Matrix.toEuclideanLin U₁)
    let Si : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
      LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))
    let Y_tilde : Matrix (Fin (n + k)) (Fin n) 𝕜 :=
      inexactRChFSIIter B A D mulApprox aLow lamT lamMax X Lam p
    let Snext : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
      LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * Y_tilde))
    IsUnit (U₁ᴴ * (CFC.sqrt B * Y_tilde)) ∧ Snext.maxPrincipalAngle S < Real.pi / 2 ∧
      Real.tan (Snext.maxPrincipalAngle S) < Real.tan (Si.maxPrincipalAngle S) ∧
      Snext.maxPrincipalAngle S < Si.maxPrincipalAngle S := by
  dsimp only; set U₁ := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
  set S := LinearMap.range (Matrix.toEuclideanLin U₁); set X_hat := CFC.sqrt B * X
  set Si := LinearMap.range (Matrix.toEuclideanLin X_hat); set θ := Si.maxPrincipalAngle S
  set Y_tilde := inexactRChFSIIter B A D mulApprox aLow lamT lamMax X Lam p
  set Y_tilde_hat := CFC.sqrt B * Y_tilde
  set Snext := LinearMap.range (Matrix.toEuclideanLin Y_tilde_hat)
  set θ_next := Snext.maxPrincipalAngle S; set C_p := scaledChebPoly aLow lamT lamMax p
  set lam_n := lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
  set lam_np1 := lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩))
  set eta_p := rChFSIErrEta B A D Lam γ_m aLow lamT lamMax p
  set etaTilde_p := rChFSIErrEtaTilde B A D Lam γ_m aLow lamT lamMax p
  have hθ_lt : θ < Real.pi / 2 := (tan_maxPrincipalAngle_range_unitary_cols hU hZ₁).1
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hX_hat : X_hatᴴ * X_hat = 1 := (conjTranspose_cfcSqrt_mul hB X).trans hX
  let Delta_hat := Y_tilde_hat - Polynomial.aeval (transformedHermitian B A) C_p * X_hat
  have hDelta_eq : Delta_hat =
      CFC.sqrt B * (Y_tilde - chfsiIter (ghepOp B A) aLow lamT lamMax X p) := by
    dsimp only [Delta_hat, Y_tilde_hat, X_hat, C_p]
    rw [chfsiIter_eq_aeval (ghepOp B A) h ha X p, ← Matrix.mul_assoc,
      ← sqrt_mul_aeval_ghepOp hB A _, Matrix.mul_assoc, Matrix.mul_sub]
  have hdk := dkboundGen B A D mulApprox (isUnit_of_posDef hB) hD h ha hγ hmul X Lam p
  have hres := twoNormBound hB hU hspec X hX Lam hLam
  have hη_nn : 0 ≤ γ_m * eta_p + ‖D⁻¹ - B⁻¹‖ * etaTilde_p :=
    add_nonneg (mul_nonneg hγ (rChFSIErrEta_nonneg B A D Lam hγ aLow lamT lamMax p))
      (mul_nonneg (norm_nonneg _) (rChFSIErrEtaTilde_nonneg B A D Lam γ_m aLow lamT lamMax p))
  have hDelta_le : ‖Delta_hat‖ ≤
      2 * (‖CFC.sqrt B‖ * ‖(CFC.sqrt B)⁻¹‖) * ‖transformedHermitian B A‖ *
        (γ_m * eta_p + ‖D⁻¹ - B⁻¹‖ * etaTilde_p) * Real.sin θ := by
    rw [hDelta_eq]; exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul_of_nonneg_left (hdk.trans (mul_le_mul_of_nonneg_left hres hη_nn))
        (norm_nonneg _)).trans_eq (by ring))
  have hsin_sec_csc : Real.sin θ * ((Real.cos θ)⁻¹ + (Real.sin θ)⁻¹) = 1 + Real.tan θ := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne', hsin_pos.ne']; ring
  have hreq : ‖Delta_hat‖ * ((Real.cos θ)⁻¹ + (Real.sin θ)⁻¹) <
      |C_p.eval lam_n| - |C_p.eval lam_np1| :=
    ((mul_le_mul_of_nonneg_right hDelta_le (by positivity)).trans_eq
      (by rw [mul_assoc _ (Real.sin θ), hsin_sec_csc])).trans_lt hsuff
  have hDelta_lt : ‖Delta_hat‖ < |C_p.eval lam_n| * Real.cos θ := by
    have h1 : ‖Delta_hat‖ * (Real.cos θ)⁻¹ < |C_p.eval lam_n| := by
      have : 0 ≤ ‖Delta_hat‖ * (Real.sin θ)⁻¹ := by positivity
      have : 0 ≤ |C_p.eval lam_np1| := abs_nonneg _
      linarith [mul_add ‖Delta_hat‖ (Real.cos θ)⁻¹ (Real.sin θ)⁻¹]
    calc ‖Delta_hat‖ = (‖Delta_hat‖ * (Real.cos θ)⁻¹) * Real.cos θ := by
          rw [mul_assoc, inv_mul_cancel₀ hcos_pos.ne', mul_one]
      _ < |C_p.eval lam_n| * Real.cos θ := mul_lt_mul_of_pos_right h1 hcos_pos
  obtain ⟨⟨hY_Z₁, hθ_next_lt⟩, htan_le⟩ :=
    apprxConv hn hk hA hB hU hlam_mono hspec h ha hlamT hlamMax p
      X_hat Y_tilde_hat hX_hat hZ₁ hθ_pos hDelta_lt
  have htan_lt : Real.tan θ_next < Real.tan θ :=
    htan_le.trans_lt ((apprxConv_strict_decrease_iff hθ_pos hθ_lt hDelta_lt).mpr hreq)
  have hθ_strict : θ_next < θ := by
    have harc := Real.arctan_strictMono htan_lt
    rwa [Real.arctan_tan (by linarith [Snext.maxPrincipalAngle_nonneg S, Real.pi_pos]) hθ_next_lt,
      Real.arctan_tan (by linarith [Real.pi_pos]) hθ_lt] at harc
  exact ⟨hY_Z₁, hθ_next_lt, htan_lt, hθ_strict⟩

end InexactRChFSIError

end Papers.arxiv_2503_22652
