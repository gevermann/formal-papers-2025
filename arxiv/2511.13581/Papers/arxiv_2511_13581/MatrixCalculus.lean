module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Detlef Lehmann, "Thermodynamics of the
   Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation",
   arXiv:2511.13581 (v1), https://arxiv.org/abs/2511.13581v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Adjugate
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Cayley
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2511_13581.BlockMatrices

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Matrix

/-!
# Matrix Calculus, Pfaffian Derivatives, and Girsanov Drift/Potential Algebra

Sections 5.2–5.4 of `arXiv:2511.13581v1` (lines 2025–3136): resolvent expansions (Lemma 5.1),
Pfaffian derivatives and second-order expansion (Lemma 5.2), Cayley/channel/block-Pfaffian algebra
(Theorem 5.3(b–d), including `inv_fromBlocks_G_neg_one`), $(w_i, \varepsilon_i)$-independent
Girsanov drift (Theorem 5.4), Hubbard energy potential (Theorem 5.5), and $\tilde{G} = i G$
rescaling (Section 5.4). Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2511_13581
open Matrix

/-! ### Section 1: Lemma 5.1 — Matrix Inverse Resolvent Identities -/
section Lemma51
variable {n R : Type*} [Fintype n] [DecidableEq n]

/-- Resolvent difference identity $A_t^{-1} - A_s^{-1} = A_t^{-1}(A_s - A_t)A_s^{-1}$. -/
theorem inv_sub_inv_eq [CommRing R] {At As : Matrix n n R}
    (hAt : IsUnit At.det) (hAs : IsUnit As.det) : At⁻¹ - As⁻¹ = At⁻¹ * (As - At) * As⁻¹ := by
  rw [mul_sub, sub_mul, mul_assoc At⁻¹ As As⁻¹, mul_nonsing_inv As hAs, mul_one,
    nonsing_inv_mul At hAt, one_mul]

/-- One-step iterated resolvent identity. -/
theorem inv_sub_inv_one_step [CommRing R] {At As : Matrix n n R}
    (hAt : IsUnit At.det) (hAs : IsUnit As.det) :
    At⁻¹ - As⁻¹ = At⁻¹ * (As - At) * As⁻¹ * (As - At) * As⁻¹ + As⁻¹ * (As - At) * As⁻¹ := by
  have h := inv_sub_inv_eq hAt hAs
  conv_lhs => rw [h, show At⁻¹ * (As - At) * As⁻¹ = (At⁻¹ - As⁻¹) * (As - At) * As⁻¹ +
    As⁻¹ * (As - At) * As⁻¹ by simp [sub_mul], h]

/-- Exact two-step resolvent expansion in $\Delta A = A_t - A_s$. -/
theorem inv_sub_inv_two_step [CommRing R] {At As : Matrix n n R}
    (hAt : IsUnit At.det) (hAs : IsUnit As.det) : let dA := At - As
    At⁻¹ - As⁻¹ = -(As⁻¹ * dA * As⁻¹) + As⁻¹ * dA * As⁻¹ * dA * As⁻¹
      - At⁻¹ * dA * As⁻¹ * dA * As⁻¹ * dA * As⁻¹ := by
  intro dA; rw [inv_sub_inv_one_step hAt hAs, show At⁻¹ * (As - At) * As⁻¹ * (As - At) * As⁻¹ =
      (At⁻¹ - As⁻¹) * (As - At) * As⁻¹ * (As - At) * As⁻¹ +
      As⁻¹ * (As - At) * As⁻¹ * (As - At) * As⁻¹ by simp [sub_mul],
    inv_sub_inv_eq hAt hAs, show As - At = -dA from (neg_sub At As).symm]
  simp only [mul_neg, neg_mul, neg_neg]; abel

private lemma continuousAt_inv_of_isUnit {A : Matrix n n ℂ} (hA : IsUnit A.det) :
    ContinuousAt (Inv.inv : Matrix n n ℂ → Matrix n n ℂ) A :=
  continuousAt_matrix_inv A (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hA.ne_zero)

/-- Directional derivative of $s \mapsto (A + s H)^{-1}$ at $s = 0$. -/
theorem hasDerivAt_inv_add_smul {A H : Matrix n n ℂ} (hA : IsUnit A.det) :
    HasDerivAt (fun s : ℂ ↦ (A + s • H)⁻¹) (-(A⁻¹ * H * A⁻¹)) 0 := by
  have hl : Continuous (fun s : ℂ ↦ A + s • H) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont : Filter.Tendsto (fun s : ℂ ↦ (A + s • H)⁻¹) (nhdsWithin 0 {0}ᶜ) (nhds A⁻¹) :=
    (continuousAt_inv_of_isUnit hA).tendsto.comp
      (by simpa using (hl.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  have hev : ∀ᶠ s : ℂ in nhdsWithin 0 {0}ᶜ, IsUnit (A + s • H).det :=
    ((hl.matrix_det.continuousAt.eventually_ne (by simpa using hA.ne_zero)).filter_mono
      nhdsWithin_le_nhds).mono fun _ ↦ isUnit_iff_ne_zero.mpr
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
    hasDerivAt_iff_tendsto_slope_zero.mpr <|
      ((((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp
        ((hcont.mul tendsto_const_nhds).mul tendsto_const_nhds)).neg).congr'
      ((hev.and self_mem_nhdsWithin).mono fun s ⟨hs, hs0⟩ ↦ ?_)
  have hsub := congrFun (congrFun (inv_sub_inv_eq hs hA) i) j
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, sub_add_cancel_left,
    Matrix.sub_apply, mul_neg, neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul] at hsub ⊢
  rw [hsub]; field_simp [show s ≠ 0 from hs0]; rfl

section InvAsymptotics
open scoped Matrix.Norms.Operator
/-- Asymptotic resolvent expansion $(A_s + dA)^{-1} - A_s^{-1}$ up to $O(\|dA\|^3)$. -/
theorem inv_sub_inv_isBigO_cube {As : Matrix n n ℂ} (hAs : IsUnit As.det) :
    Asymptotics.IsBigO (nhds (0 : Matrix n n ℂ))
      (fun dA ↦ (As + dA)⁻¹ - As⁻¹ - (-(As⁻¹ * dA * As⁻¹) + As⁻¹ * dA * As⁻¹ * dA * As⁻¹))
      (fun dA ↦ ‖dA‖ ^ 3) := by
  have hadd : Continuous (fun dA : Matrix n n ℂ ↦ As + dA) := continuous_const.add continuous_id
  have hev : ∀ᶠ dA : Matrix n n ℂ in nhds 0, IsUnit (As + dA).det ∧ ‖(As + dA)⁻¹‖ ≤ ‖As⁻¹‖ + 1 :=
    ((hadd.matrix_det.continuousAt.eventually_ne (by simpa using hAs.ne_zero)).mono
      fun _ ↦ isUnit_iff_ne_zero.mpr).and
      ((((by simpa using continuousAt_inv_of_isUnit hAs : ContinuousAt Inv.inv (As + 0)).comp
        hadd.continuousAt).norm.eventually (gt_mem_nhds (by simp))).mono fun _ h ↦ h.le)
  refine Asymptotics.isBigO_iff.mpr ⟨(‖As⁻¹‖ + 1) * ‖As⁻¹‖ ^ 3, hev.mono fun dA ⟨hu, hnorm⟩ ↦ ?_⟩
  rw [show (As + dA)⁻¹ - As⁻¹ - (-(As⁻¹ * dA * As⁻¹) + As⁻¹ * dA * As⁻¹ * dA * As⁻¹) =
      -((As + dA)⁻¹ * dA * As⁻¹ * dA * As⁻¹ * dA * As⁻¹) by
        have h := inv_sub_inv_two_step hu hAs; simp only [add_sub_cancel_left] at h; rw [h]; abel,
    norm_neg, Real.norm_of_nonneg (pow_nonneg (norm_nonneg dA) 3)]
  calc ‖(As + dA)⁻¹ * dA * As⁻¹ * dA * As⁻¹ * dA * As⁻¹‖
      ≤ ‖(As + dA)⁻¹‖ * ‖dA‖ * ‖As⁻¹‖ * ‖dA‖ * ‖As⁻¹‖ * ‖dA‖ * ‖As⁻¹‖ := by
        grw [norm_mul_le, norm_mul_le, norm_mul_le, norm_mul_le, norm_mul_le, norm_mul_le]
    _ ≤ (‖As⁻¹‖ + 1) * ‖As⁻¹‖ ^ 3 * ‖dA‖ ^ 3 := by
        rw [show ‖(As + dA)⁻¹‖ * ‖dA‖ * ‖As⁻¹‖ * ‖dA‖ * ‖As⁻¹‖ * ‖dA‖ * ‖As⁻¹‖ =
          ‖(As + dA)⁻¹‖ * ‖As⁻¹‖ ^ 3 * ‖dA‖ ^ 3 by ring]; gcongr
end InvAsymptotics
end Lemma51

/-! ### Section 2: Lemma 5.2 — Pfaffian Derivatives and Second-Order Expansion -/
section Lemma52
private lemma isAlternating_complex {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : Aᵀ = -A) :
    A.IsAlternating := (isAlternating_iff_transpose_eq_neg
  (fun z hz ↦ (mul_eq_zero.mp (by simpa [two_mul] using hz)).resolve_left two_ne_zero) A).mpr hA
private lemma hasDerivAt_mat_line {k : ℕ} (A H : Matrix (Fin k) (Fin k) ℂ) (s : ℂ) :
    HasDerivAt (fun t : ℂ ↦ A + t • H) H s := hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ by
  simpa using ((hasDerivAt_id s).mul_const (H i j)).const_add (A i j)

variable {m : ℕ} {A H H₁ H₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}

/-- First directional derivative of the Pfaffian:
$\frac{d}{dt}\big|_0 \mathrm{Pf}(A + t H) = \frac{\mathrm{Pf}(A)}{2}\mathrm{Tr}(A^{-1}H)$. -/
theorem hasDerivAt_pfaffian_add_smul (hA : Aᵀ = -A) (hu : IsUnit A.det) (hH : Hᵀ = -H) :
    HasDerivAt (fun t : ℂ ↦ (A + t • H).pfaffian) ((A.pfaffian / 2) * (A⁻¹ * H).trace) 0 := by
  have hd := hasDerivAt_pfaffian_of_isAlternating (hasDerivAt_mat_line A H 0)
    (isAlternating_complex hH)
  simp only [zero_smul, add_zero] at hd
  rw [pfaffianAdjugate_eq_pfaffian_smul_inv (isAlternating_complex hA) hu,
    Matrix.smul_mul, trace_smul, smul_eq_mul] at hd; convert hd using 1; ring

/-- Entrywise derivative $\frac{\partial}{\partial A_{ij}} \mathrm{Pf}(A) =
\frac{\mathrm{Pf}(A)}{2} (A^{-1})_{ji}$ along skew-symmetric variations. -/
theorem hasDerivAt_pfaffian_entry (hA : Aᵀ = -A) (hu : IsUnit A.det) (i j : Fin (2 * m)) :
    HasDerivAt (fun t : ℂ ↦ (A + t • ((1 / 2 : ℂ) •
      (Matrix.single i j (1 : ℂ) - Matrix.single j i (1 : ℂ)))).pfaffian)
      ((A.pfaffian / 2) * A⁻¹ j i) 0 := by
  set S : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
    (1 / 2 : ℂ) • (single i j (1 : ℂ) - single j i (1 : ℂ))
  have hinv : (A⁻¹)ᵀ = -A⁻¹ := by
    rw [transpose_nonsing_inv, hA]; exact inv_eq_right_inv
      (by rw [neg_mul, mul_neg, neg_neg, mul_nonsing_inv A hu])
  have hs (p q : Fin (2 * m)) : (A⁻¹ * single p q (1 : ℂ)).trace = A⁻¹ q p := by
    simp [trace, Matrix.mul_apply, Matrix.single_apply, ite_and]
  have htr : (A⁻¹ * S).trace = A⁻¹ j i := by
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, mul_sub, trace_sub, hs i j, hs j i,
      show A⁻¹ i j = -A⁻¹ j i by simpa using congrFun (congrFun hinv j) i]; ring
  simpa [htr] using hasDerivAt_pfaffian_add_smul hA hu (by
    rw [transpose_smul, transpose_sub, transpose_single, transpose_single, ← neg_sub, smul_neg] :
      Sᵀ = -S)

/-- Bilinear second derivative of $\mathrm{Pf}(A + t H_1 + s H_2)$ at $s = t = 0$. -/
theorem hasDerivAt_deriv_pfaffian_bilinear (hA : Aᵀ = -A) (hu : IsUnit A.det)
    (hH₁ : H₁ᵀ = -H₁) (hH₂ : H₂ᵀ = -H₂) :
    HasDerivAt (fun s : ℂ ↦ deriv (fun t : ℂ ↦ (A + t • H₁ + s • H₂).pfaffian) 0)
      (A.pfaffian * ((1 / 4 : ℂ) * (A⁻¹ * H₁).trace * (A⁻¹ * H₂).trace
        - (1 / 2 : ℂ) * (A⁻¹ * H₁ * A⁻¹ * H₂).trace)) 0 := by
  have htr_d : HasDerivAt (fun s : ℂ ↦ ((A + s • H₂)⁻¹ * H₁).trace)
      (-((A⁻¹ * H₂ * A⁻¹ * H₁).trace)) 0 := by
    convert HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ HasDerivAt.fun_sum (u := Finset.univ)
      fun j _ ↦ (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_inv_add_smul (H := H₂) hu) i) j
        |>.mul_const (H₁ j i)) using 1
    · ext s; simp [Matrix.trace, Matrix.mul_apply]
    · change -(∑ i, ∑ j, (A⁻¹ * H₂ * A⁻¹) i j * H₁ j i) = _; simp [Finset.sum_neg_distrib]
  have hev : ∀ᶠ s : ℂ in nhds 0, (A + s • H₂).det ≠ 0 :=
    ((continuous_const.add (continuous_id.smul continuous_const)).matrix_det.continuousAt
      |>.eventually_ne (by simpa using hu.ne_zero))
  have heq : (fun s : ℂ ↦ deriv (fun t : ℂ ↦ (A + t • H₁ + s • H₂).pfaffian) 0) =ᶠ[nhds 0]
      (fun s : ℂ ↦ (1 / 2 : ℂ) * ((A + s • H₂).pfaffian * ((A + s • H₂)⁻¹ * H₁).trace)) :=
    hev.mono fun s hs ↦ by
      dsimp only; rw [show (fun t : ℂ ↦ (A + t • H₁ + s • H₂).pfaffian) =
          fun t : ℂ ↦ ((A + s • H₂) + t • H₁).pfaffian from funext fun t ↦ by congr 1; abel,
        (hasDerivAt_pfaffian_add_smul (by simp [hA, hH₂, add_comm])
          (isUnit_iff_ne_zero.mpr hs) hH₁).deriv]; ring
  convert (((hasDerivAt_pfaffian_add_smul hA hu hH₂).mul htr_d).const_mul
    (1 / 2 : ℂ)).congr_of_eventuallyEq heq using 1
  simp only [zero_smul, add_zero, show (A⁻¹ * H₂ * A⁻¹ * H₁).trace = (A⁻¹ * H₁ * A⁻¹ * H₂).trace by
    simpa [Matrix.mul_assoc] using Matrix.trace_mul_comm (A⁻¹ * H₂) (A⁻¹ * H₁)]; ring

/-- Second directional derivative of $t \mapsto \mathrm{Pf}(A + t H)$ at $t = 0$. -/
theorem deriv_deriv_pfaffian_add_smul (hA : Aᵀ = -A) (hu : IsUnit A.det) (hH : Hᵀ = -H) :
    deriv (deriv (fun t : ℂ ↦ (A + t • H).pfaffian)) 0 = A.pfaffian *
      ((1 / 4 : ℂ) * (A⁻¹ * H).trace ^ 2 - (1 / 2 : ℂ) * (A⁻¹ * H * A⁻¹ * H).trace) := by
  have hshift : (deriv fun t : ℂ ↦ (A + t • H).pfaffian) =
      fun s : ℂ ↦ deriv (fun t : ℂ ↦ (A + t • H + s • H).pfaffian) 0 := funext fun s ↦ by
    rw [show (fun t : ℂ ↦ (A + t • H + s • H).pfaffian) =
        fun t : ℂ ↦ ((A + s • H) + t • H).pfaffian from funext fun t ↦ by congr 1; abel,
      (Matrix.hasDerivAt_pfaffian_of_isAlternating (hasDerivAt_mat_line A H s)
        (isAlternating_complex hH)).deriv, (Matrix.hasDerivAt_pfaffian_of_isAlternating
        (hasDerivAt_mat_line (A + s • H) H 0) (isAlternating_complex hH)).deriv]; simp
  rw [hshift, (hasDerivAt_deriv_pfaffian_bilinear hA hu hH hH).deriv]; ring

open Polynomial in
/-- Exact polynomial expansion of $\mathrm{Pf}(A + t H)$ up to $t^3 R(t)$. -/
theorem pfaffian_add_smul_poly_expansion (hA : Aᵀ = -A) (hu : IsUnit A.det) (hH : Hᵀ = -H) :
    ∃ R : Polynomial ℂ, ∀ t : ℂ, (A + t • H).pfaffian =
      A.pfaffian * (1 + (t / 2) * (A⁻¹ * H).trace + (t ^ 2 / 8) * (A⁻¹ * H).trace ^ 2
        - (t ^ 2 / 4) * (A⁻¹ * H * A⁻¹ * H).trace) + t ^ 3 * R.eval t := by
  let P : Polynomial ℂ := (A.map C + (X : Polynomial ℂ) • H.map C).pfaffian
  have hPeval (t : ℂ) : P.eval t = (A + t • H).pfaffian := by
    change evalRingHom t _ = _; rw [RingHom.map_pfaffian]; congr 1; ext i j; simp; ring
  have hd1 : deriv (fun t : ℂ ↦ P.eval t) = fun t ↦ (derivative P).eval t :=
    funext fun t ↦ (P.hasDerivAt t).deriv
  have hc0 : P.coeff 0 = A.pfaffian := by simpa [coeff_zero_eq_eval_zero] using hPeval 0
  have hc1 : P.coeff 1 = (A.pfaffian / 2) * (A⁻¹ * H).trace := by
    have h1 := congrFun hd1 0
    rw [funext hPeval, (hasDerivAt_pfaffian_add_smul hA hu hH).deriv] at h1
    simpa [← coeff_zero_eq_eval_zero, coeff_derivative] using h1.symm
  have hc2 : P.coeff 2 = A.pfaffian *
      ((1 / 8 : ℂ) * (A⁻¹ * H).trace ^ 2 - (1 / 4 : ℂ) * (A⁻¹ * H * A⁻¹ * H).trace) := by
    have hd2 : deriv (deriv (fun t : ℂ ↦ P.eval t)) 0 = 2 * P.coeff 2 := by
      rw [hd1, ((derivative P).hasDerivAt 0).deriv, ← coeff_zero_eq_eval_zero]
      simp [coeff_derivative]; ring
    rw [funext hPeval, deriv_deriv_pfaffian_add_smul hA hu hH] at hd2; linear_combination -hd2 / 2
  have h0 := (X_mul_divX_add P).symm; have h1 := (X_mul_divX_add P.divX).symm
  have h2 := (X_mul_divX_add P.divX.divX).symm; simp only [coeff_divX] at h1 h2
  refine ⟨P.divX.divX.divX, fun t ↦ ?_⟩; rw [← hPeval t]
  conv_lhs => rw [show P = C (P.coeff 0) + C (P.coeff 1) * X + C (P.coeff 2) * X ^ 2 +
    X ^ 3 * P.divX.divX.divX by linear_combination h0 + X * h1 + X ^ 2 * h2]
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, hc0, hc1, hc2]; ring

/-- Second-order $O(t^3)$ and $o(t^2)$ asymptotic expansions of $\mathrm{Pf}(A + t H)$. -/
theorem pfaffian_add_smul_asymptotics (hA : Aᵀ = -A) (hu : IsUnit A.det) (hH : Hᵀ = -H) :
    let rem : ℂ → ℂ := fun t ↦ (A + t • H).pfaffian - A.pfaffian * (1 + (t / 2) * (A⁻¹ * H).trace
      + (t ^ 2 / 8) * (A⁻¹ * H).trace ^ 2 - (t ^ 2 / 4) * (A⁻¹ * H * A⁻¹ * H).trace)
    Asymptotics.IsBigO (nhds (0 : ℂ)) rem (fun t : ℂ ↦ t ^ 3) ∧
      Asymptotics.IsLittleO (nhds (0 : ℂ)) rem (fun t : ℂ ↦ t ^ 2) := by
  intro rem; obtain ⟨R, hR⟩ := pfaffian_add_smul_poly_expansion hA hu hH
  have hO : Asymptotics.IsBigO (nhds (0 : ℂ)) rem (fun t : ℂ ↦ t ^ 3) := by
    rw [show rem = fun t : ℂ ↦ t ^ 3 * R.eval t from funext fun t ↦ by
      dsimp [rem]; rw [hR t, add_sub_cancel_left]]
    simpa using (Asymptotics.isBigO_refl (fun t : ℂ ↦ t ^ 3) (nhds 0)).mul
      (R.continuousAt.isBigO_one ℂ)
  refine ⟨hO, hO.trans_isLittleO ?_⟩
  convert (Asymptotics.isBigO_refl (fun t : ℂ ↦ t ^ 2) (nhds 0)).mul_isLittleO
    ((Asymptotics.isLittleO_one_iff ℂ).mpr (continuous_id.tendsto 0)) using 1 <;>
    (ext t; simp [pow_succ])
end Lemma52

/-! ### Section 3: Block Helpers and Theorem 5.3(b, c, d) Algebra -/
section BlockCalculus
variable {Γ ι R : Type*}
private abbrev M (Γ : Type*) := Matrix Γ Γ ℂ
private abbrev SM (Γ : Type*) := Matrix (SpinSite Γ) (SpinSite Γ) ℂ
private abbrev MM (Γ : Type*) := Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ
private abbrev S (a b c d : M Γ) := ofSpinBlocks a b c d
private abbrev F (a b c d : SM Γ) := ofFlavorBlocks a b c d
private abbrev db [DecidableEq Γ] (G : MM Γ) f₁ σ₁ f₂ σ₂ := diagExtract (subBlock G f₁ σ₁ f₂ σ₂)
private abbrev sb (G : MM Γ) f₁ σ₁ f₂ σ₂ := subBlock G f₁ σ₁ f₂ σ₂

@[local simp] private lemma ofSpinBlocks_mul [Fintype Γ] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : M Γ) :
    ofSpinBlocks a₁ b₁ c₁ d₁ * ofSpinBlocks a₂ b₂ c₂ d₂ =
      S (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂) (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> simp [S, Matrix.mul_apply, Fintype.sum_prod_type]
@[local simp] private lemma ofFlavorBlocks_mul [Fintype Γ] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : SM Γ) :
    ofFlavorBlocks a₁ b₁ c₁ d₁ * ofFlavorBlocks a₂ b₂ c₂ d₂ =
      F (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂) (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext ⟨f₁, p⟩ ⟨f₂, q⟩; fin_cases f₁ <;> fin_cases f₂ <;>
    simp [F, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
@[local simp] private lemma ofSpinBlocks_sum (s : Finset ι) (a b c d : ι → M Γ) :
    ∑ j ∈ s, ofSpinBlocks (a j) (b j) (c j) (d j) = S (∑ j ∈ s, a j) (∑ j ∈ s, b j)
      (∑ j ∈ s, c j) (∑ j ∈ s, d j) := by
  ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> simp [S, Matrix.sum_apply]
@[local simp] private lemma ofFlavorBlocks_sum (s : Finset ι) (a b c d : ι → SM Γ) :
    ∑ j ∈ s, ofFlavorBlocks (a j) (b j) (c j) (d j) =
      F (∑ j ∈ s, a j) (∑ j ∈ s, b j) (∑ j ∈ s, c j) (∑ j ∈ s, d j) := by
  ext ⟨f₁, p⟩ ⟨f₂, q⟩; fin_cases f₁ <;> fin_cases f₂ <;> simp [F, Matrix.sum_apply]
@[local simp] private lemma smul_ofSpinBlocks (c : ℂ) (a b d e : M Γ) : c • ofSpinBlocks a b d e =
    S (c • a) (c • b) (c • d) (c • e) := by ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> rfl
@[local simp] private lemma smul_ofFlavorBlocks (c : ℂ) (a b d e : SM Γ) :
    c • ofFlavorBlocks a b d e = F (c • a) (c • b) (c • d) (c • e) := by
  ext ⟨f₁, p⟩ ⟨f₂, q⟩; fin_cases f₁ <;> fin_cases f₂ <;> rfl
@[local simp] private lemma sub_ofSpinBlocks (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : M Γ) :
    ofSpinBlocks a₁ b₁ c₁ d₁ - ofSpinBlocks a₂ b₂ c₂ d₂ =
      S (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> rfl
@[local simp] private lemma sub_ofFlavorBlocks (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : SM Γ) :
    ofFlavorBlocks a₁ b₁ c₁ d₁ - ofFlavorBlocks a₂ b₂ c₂ d₂ =
      F (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  ext ⟨f₁, p⟩ ⟨f₂, q⟩; fin_cases f₁ <;> fin_cases f₂ <;> rfl
@[local simp] private lemma trace_ofSpinBlocks [Fintype Γ] (a b c d : M Γ) :
    (ofSpinBlocks a b c d).trace = a.trace + d.trace := by simp [trace, Fintype.sum_prod_type]
@[local simp] private lemma trace_ofFlavorBlocks [Fintype Γ] (a b c d : SM Γ) :
    (ofFlavorBlocks a b c d).trace = a.trace + d.trace := by
  simp [trace, Fintype.sum_prod_type, Fin.sum_univ_two]
@[local simp] private lemma unitDiag_mul_self [Fintype Γ] [DecidableEq Γ] (j₀ : Γ) :
    unitDiag (R := ℂ) j₀ * unitDiag j₀ = unitDiag j₀ := by
  ext i j; simp only [unitDiag_def, diagonal_mul_diagonal, diagonal_apply]; split_ifs <;> simp_all
@[local simp] private lemma sum_unitDiag [Fintype Γ] [DecidableEq Γ] :
    ∑ j₀ : Γ, unitDiag (R := ℂ) j₀ = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.sum_apply, unitDiag_apply, Matrix.one_apply, hij]
@[local simp] private lemma trace_mul_unitDiag [Fintype Γ] [DecidableEq Γ] (A : M Γ) (j₀ : Γ) :
    (A * unitDiag (R := ℂ) j₀).trace = A j₀ j₀ := by simp [trace, unitDiag_def, mul_diagonal]
@[local simp] private lemma trace_mul_diagExtract [Fintype Γ] [DecidableEq Γ] (A B : M Γ) :
    (A * diagExtract B).trace = ∑ j : Γ, A j j * B j j := by
  simp [trace, diagExtract_def, mul_diagonal]
private lemma one_eq_ofFlavorBlocks [DecidableEq Γ] : (1 : MM Γ) = F (S 1 0 0 1) 0 0 (S 1 0 0 1) :=
  by ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩; fin_cases f₁ <;> fin_cases f₂ <;> cases σ₁ <;> cases σ₂ <;>
       by_cases hij : i = j <;> simp [F, S, Matrix.one_apply, hij]
private lemma skew_entry {G : MM Γ} (hG : Gᵀ = -G) (p q : MajoranaIdx Γ) : G q p = -G p q := by
  simpa [transpose_apply] using congrFun (congrFun hG p) q
private lemma diagExtract_subBlock_self [DecidableEq Γ] {G : MM Γ} (hG : Gᵀ = -G) (f : Fin 2)
    (σ : Spin) : db G f σ f σ = 0 := by
  ext i j; simp only [db, diagExtract_apply, subBlock_apply, Matrix.zero_apply]
  split_ifs; · linear_combination (skew_entry hG (f, σ, i) (f, σ, i)) / 2
  · rfl
private lemma diagExtract_subBlock_swap [DecidableEq Γ] {G : MM Γ} (hG : Gᵀ = -G) (f₁ f₂ : Fin 2)
    (σ₁ σ₂ : Spin) : db G f₂ σ₂ f₁ σ₁ = -db G f₁ σ₁ f₂ σ₂ := by
  ext i j; simp only [db, diagExtract_apply, subBlock_apply, Matrix.neg_apply]
  split_ifs; · exact skew_entry hG (f₁, σ₁, i) (f₂, σ₂, i)
  · simp
private lemma block4_eta (G : MM Γ) : G = F
    (S (sb G 0 .up 0 .up) (sb G 0 .up 0 .down) (sb G 0 .down 0 .up) (sb G 0 .down 0 .down))
    (S (sb G 0 .up 1 .up) (sb G 0 .up 1 .down) (sb G 0 .down 1 .up) (sb G 0 .down 1 .down))
    (S (sb G 1 .up 0 .up) (sb G 1 .up 0 .down) (sb G 1 .down 0 .up) (sb G 1 .down 0 .down))
    (S (sb G 1 .up 1 .up) (sb G 1 .up 1 .down) (sb G 1 .down 1 .up) (sb G 1 .down 1 .down)) := by
  ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩; fin_cases f₁ <;> fin_cases f₂ <;> cases σ₁ <;> cases σ₂ <;> rfl
private lemma chanD_eq [DecidableEq Γ] (ν₁ ε₁ : ℂ) (j : Γ) : chanD ν₁ ε₁ j = ν₁ • F 0
    (S (unitDiag j) 0 0 (-(ε₁ • unitDiag j))) (S (-unitDiag j) 0 0 (ε₁ • unitDiag j)) 0 := rfl
private lemma chanE_eq [DecidableEq Γ] (ν₂ ε₂ : ℂ) (j : Γ) : chanE ν₂ ε₂ j = ν₂ • F 0
    (S 0 (unitDiag j) (ε₂ • unitDiag j) 0) (S 0 (-(ε₂ • unitDiag j)) (-unitDiag j) 0) 0 := rfl
private lemma chanF_eq [DecidableEq Γ] (ν₃ ε₃ : ℂ) (j : Γ) : chanF ν₃ ε₃ j = ν₃ • F
    (S 0 (unitDiag j) (-unitDiag j) 0) 0 0 (S 0 (ε₃ • unitDiag j) (-(ε₃ • unitDiag j)) 0) := rfl
private lemma DG_eq [DecidableEq Γ] (G : MM Γ) : DG G = F
    (S 0 (db G 1 .up 1 .down) (-db G 1 .up 1 .down) 0)
    (S (-db G 0 .down 1 .down) (db G 0 .down 1 .up) (db G 0 .up 1 .down) (-db G 0 .up 1 .up))
    (S (db G 0 .down 1 .down) (-db G 0 .up 1 .down) (-db G 0 .down 1 .up) (db G 0 .up 1 .up))
    (S 0 (db G 0 .up 0 .down) (-db G 0 .up 0 .down) 0) := rfl
private lemma D1G_eq [DecidableEq Γ] (ε₁ : ℂ) (G : MM Γ) : D1G ε₁ G = F
    (S 0 (db G 1 .up 1 .down) (-db G 1 .up 1 .down) 0)
    (S (-(ε₁ • db G 0 .up 1 .up)) (db G 0 .down 1 .up) (db G 0 .up 1 .down)
      (-(ε₁ • db G 0 .down 1 .down)))
    (S (ε₁ • db G 0 .up 1 .up) (-db G 0 .up 1 .down) (-db G 0 .down 1 .up)
      (ε₁ • db G 0 .down 1 .down)) (S 0 (db G 0 .up 0 .down) (-db G 0 .up 0 .down) 0) := rfl
private lemma D2G_eq [DecidableEq Γ] (ε₂ : ℂ) (G : MM Γ) : D2G ε₂ G = F
    (S 0 (db G 1 .up 1 .down) (-db G 1 .up 1 .down) 0)
    (S (-db G 0 .down 1 .down) (-(ε₂ • db G 0 .up 1 .down)) (-(ε₂ • db G 0 .down 1 .up))
      (-db G 0 .up 1 .up))
    (S (db G 0 .down 1 .down) (ε₂ • db G 0 .down 1 .up) (ε₂ • db G 0 .up 1 .down)
      (db G 0 .up 1 .up)) (S 0 (db G 0 .up 0 .down) (-db G 0 .up 0 .down) 0) := rfl
private lemma D3G_eq [DecidableEq Γ] (ε₃ : ℂ) (G : MM Γ) : D3G ε₃ G = F
    (S 0 (-(ε₃ • db G 0 .up 0 .down)) (ε₃ • db G 0 .up 0 .down) 0)
    (S (-db G 0 .down 1 .down) (db G 0 .down 1 .up) (db G 0 .up 1 .down) (-db G 0 .up 1 .up))
    (S (db G 0 .down 1 .down) (-db G 0 .up 1 .down) (-db G 0 .down 1 .up) (db G 0 .up 1 .up))
    (S 0 (-(ε₃ • db G 1 .up 1 .down)) (ε₃ • db G 1 .up 1 .down) 0) := rfl

/-- Diagonal projection identity $\sum_j 1_j A 1_j = \mathrm{diag}[A]$. -/
theorem sum_unitDiag_mul_unitDiag [Fintype Γ] [DecidableEq Γ] [Semiring R] (A : Matrix Γ Γ R) :
    ∑ j : Γ, unitDiag (R := R) j * A * unitDiag (R := R) j = diagExtract A := by
  ext r s; by_cases hrs : r = s
  · subst hrs; simp [Matrix.sum_apply, unitDiag_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
  · simp [Matrix.sum_apply, unitDiag_def, Matrix.diagonal_mul, Matrix.mul_diagonal,
      diagExtract_apply, hrs, mul_ite, ite_mul]

/-- Skew-symmetry of the Cayley transform $G = 2(I + U)^{-1} - I$ when $U^T U = I$ and
$I + U$ is invertible. -/
theorem cayley_transpose_eq_neg {n : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {U : Matrix n n R} (hU : Uᵀ * U = 1) (h1U : IsUnit (1 + U).det) :
    ((2 : R) • (1 + U)⁻¹ - 1)ᵀ = -((2 : R) • (1 + U)⁻¹ - 1) := by
  have hT : ((1 + U)⁻¹)ᵀ = U * (1 + U)⁻¹ := by
    rw [transpose_nonsing_inv]; exact inv_eq_right_inv <| by
      rw [transpose_add, transpose_one, ← mul_assoc, add_mul, one_mul, hU, add_comm,
        mul_nonsing_inv (1 + U) h1U]
  refine eq_neg_of_add_eq_zero_left ?_
  rw [transpose_sub, transpose_smul, transpose_one, hT,
    show (2 : R) • (U * (1 + U)⁻¹) - 1 + ((2 : R) • (1 + U)⁻¹ - 1) = (2 : R) •
      ((U + 1) * (1 + U)⁻¹) - (1 + 1) by rw [add_mul, one_mul, smul_add]; abel,
    add_comm U 1, mul_nonsing_inv (1 + U) h1U, two_smul, sub_self]

/-- Cayley resolvent identities $(I + U)^{-1} = \frac{1}{2}(I + G)$ and
$(I + U)^{-1} U = \frac{1}{2}(I - G)$ for $G = 2(I + U)^{-1} - I$. -/
theorem cayley_inv_identities {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (h1U : IsUnit (1 + U).det) : let G := (2 : ℂ) • (1 + U)⁻¹ - 1
    (1 + U)⁻¹ = (1 / 2 : ℂ) • (1 + G) ∧ (1 + U)⁻¹ * U = (1 / 2 : ℂ) • (1 - G) := by
  intro G; refine ⟨by ext i j; simp [G], ?_⟩
  have h := nonsing_inv_mul (1 + U) h1U; rw [mul_add, mul_one] at h
  rw [eq_sub_of_add_eq' h]; ext i j; simp [G]; ring

/-- Second-order Cayley differential algebraic identity for $\Delta G$. -/
theorem cayley_second_order_step {n : Type*} [Fintype n] [DecidableEq n] (G dh : Matrix n n ℂ) :
    (2 : ℂ) • (-(1 / 4 : ℂ) • ((1 - G) * (-dh + (1 / 2 : ℂ) • (dh * dh)) * (1 + G))
        + (1 / 8 : ℂ) • ((1 - G) * dh * (1 - G) * dh * (1 + G))) =
    (1 / 2 : ℂ) • ((1 - G) * (dh - (1 / 2 : ℂ) • (dh * G * dh)) * (1 + G)) := by
  rw [show (1 - G) * dh * (1 - G) * dh * (1 + G) = (1 - G) * (dh * dh) * (1 + G) -
      (1 - G) * (dh * G * dh) * (1 + G) by simp only [mul_sub, sub_mul, mul_one, mul_assoc]]
  simp only [mul_add, add_mul, mul_neg, neg_mul, mul_sub, sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_add, smul_sub, smul_neg, smul_smul]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul]; ring

section ChannelAlgebra
variable [Fintype Γ] [DecidableEq Γ]

/-- Channel square sums $\sum_j D_j^2 = \sum_j E_j^2 = \sum_j F_j^2 = -\nu^2 I$. -/
theorem sum_chan_mul_self {ν ε : ℂ} (hε : ε ^ 2 = 1) :
    (∑ j : Γ, chanD ν ε j * chanD ν ε j = -(ν ^ 2) • (1 : Matrix (MajoranaIdx Γ) _ ℂ)) ∧
    (∑ j : Γ, chanE ν ε j * chanE ν ε j = -(ν ^ 2) • (1 : Matrix (MajoranaIdx Γ) _ ℂ)) ∧
    (∑ j : Γ, chanF ν ε j * chanF ν ε j = -(ν ^ 2) • (1 : Matrix (MajoranaIdx Γ) _ ℂ)) := by
  have h : ν * ε * (ν * ε) = ν * ν := by linear_combination ν ^ 2 * hε
  have hrhs : -(ν ^ 2) • (1 : MM Γ) =
      F (S (-((ν * ν) • 1)) 0 0 (-((ν * ν) • 1))) 0 0 (S (-((ν * ν) • 1)) 0 0 (-((ν * ν) • 1))) :=
    by rw [one_eq_ofFlavorBlocks]; ext ⟨f₁, σ₁, r⟩ ⟨f₂, σ₂, s⟩
       fin_cases f₁ <;> fin_cases f₂ <;> cases σ₁ <;> cases σ₂ <;> simp [F, S, sq]
  rw [hrhs]; refine ⟨?_, ?_, ?_⟩ <;> (
    first | simp_rw [chanD_eq] | simp_rw [chanE_eq] | simp_rw [chanF_eq]
    simp [F, S, ← Finset.smul_sum, smul_smul, h])

/-- Individual channel quadratic-variation identities for $D_j G D_j$, $E_j G E_j$, and
$F_j G F_j$. -/
theorem sum_chan_mul_G_mul_chan {ν ε : ℂ} (hε : ε ^ 2 = 1)
    {G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hG : Gᵀ = -G) :
    (∑ j : Γ, chanD ν ε j * G * chanD ν ε j = (ν ^ 2 * ε) • D1G ε G) ∧
    (∑ j : Γ, chanE ν ε j * G * chanE ν ε j = (ν ^ 2 * ε) • D2G ε G) ∧
    (∑ j : Γ, chanF ν ε j * G * chanF ν ε j = (ν ^ 2 * ε) • D3G ε G) := by
  have h1 : ν * ε * ν = ν ^ 2 * ε ∧ ν * (ν * ε) = ν ^ 2 * ε := ⟨by ring, by ring⟩
  have h2 : (ν * ε) ^ 2 = ν ^ 2 ∧ ν ^ 2 * ε * ε = ν ^ 2 :=
    ⟨by linear_combination ν ^ 2 * hε, by linear_combination ν ^ 2 * hε⟩
  refine ⟨?_, ?_, ?_⟩ <;> (
    conv_lhs => arg 2; ext j; rw [block4_eta G]
    first | simp_rw [chanD_eq, D1G_eq] | simp_rw [chanE_eq, D2G_eq] | simp_rw [chanF_eq, D3G_eq]
    simp [F, S, db, sb, ← Finset.smul_sum, smul_smul, ← sq, sum_unitDiag_mul_unitDiag,
      diagExtract_subBlock_self hG, diagExtract_subBlock_swap hG 0 1,
      diagExtract_subBlock_swap hG 0 0 .up .down, diagExtract_subBlock_swap hG 1 1 .up .down,
      h1.1, h1.2, h2.1, h2.2])

/-- Combined three-channel quadratic-variation identity. -/
theorem sum_channels_mul_G_eq {w₁ w₂ w₃ ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ}
    (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1) (hε₃ : ε₃ ^ 2 = 1)
    (hν₁ : ν₁ ^ 2 = w₁ * ε₁) (hν₂ : ν₂ ^ 2 = w₂ * ε₂) (hν₃ : ν₃ ^ 2 = w₃ * ε₃)
    {G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hG : Gᵀ = -G) :
    ∑ j : Γ, (chanD ν₁ ε₁ j * G * chanD ν₁ ε₁ j + chanE ν₂ ε₂ j * G * chanE ν₂ ε₂ j
        + chanF ν₃ ε₃ j * G * chanF ν₃ ε₃ j) =
      w₁ • D1G ε₁ G + w₂ • D2G ε₂ G + w₃ • D3G ε₃ G := by
  simp only [Finset.sum_add_distrib, (sum_chan_mul_G_mul_chan hε₁ hG).1,
    (sum_chan_mul_G_mul_chan hε₂ hG).2.1, (sum_chan_mul_G_mul_chan hε₃ hG).2.2, hν₁, hν₂, hν₃,
    show w₁ * ε₁ * ε₁ = w₁ by linear_combination w₁ * hε₁,
    show w₂ * ε₂ * ε₂ = w₂ by linear_combination w₂ * hε₂,
    show w₃ * ε₃ * ε₃ = w₃ by linear_combination w₃ * hε₃]
end ChannelAlgebra

/-- Equivalence identifying `Fin (4 * n) ⊕ Fin (4 * n)` with `Fin (2 * (4 * n))`. -/
def blockReindex (n : ℕ) : Fin (4 * n) ⊕ Fin (4 * n) ≃ Fin (2 * (4 * n)) :=
  finSumFinEquiv.trans (finCongr (two_mul (4 * n)).symm)
/-- $8n \times 8n$ block matrix $\begin{pmatrix} A & B \\ C & D \end{pmatrix}$. -/
def blockPfMat {n : ℕ} (A B C D : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ) :
    Matrix (Fin (2 * (4 * n))) (Fin (2 * (4 * n))) ℂ :=
  (fromBlocks A B C D).submatrix (blockReindex n).symm (blockReindex n).symm

section BlockPfaffian
variable {n : ℕ} (A B C D A₂ B₂ C₂ D₂ : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ)
private lemma blockPfMat_mul : blockPfMat A B C D * blockPfMat A₂ B₂ C₂ D₂ = blockPfMat
    (A * A₂ + B * C₂) (A * B₂ + B * D₂) (C * A₂ + D * C₂) (C * B₂ + D * D₂) := by
  simp only [blockPfMat, submatrix_mul_equiv, fromBlocks_multiply]
private lemma blockPfMat_transpose : (blockPfMat A B C D)ᵀ = blockPfMat Aᵀ Cᵀ Bᵀ Dᵀ := by
  simp [blockPfMat, fromBlocks_transpose, transpose_submatrix]
private lemma blockPfMat_neg : -blockPfMat A B C D = blockPfMat (-A) (-B) (-C) (-D) := by
  ext i j; simp only [blockPfMat, Matrix.neg_apply, submatrix_apply]
  rcases (blockReindex n).symm i with a | a <;> rcases (blockReindex n).symm j with b | b <;> simp
private lemma blockPfMat_add_smul (t : ℂ) : blockPfMat A B C D + t • blockPfMat A₂ B₂ C₂ D₂ =
    blockPfMat (A + t • A₂) (B + t • B₂) (C + t • C₂) (D + t • D₂) := by
  ext i j; simp only [blockPfMat, Matrix.add_apply, Matrix.smul_apply, submatrix_apply]
  rcases (blockReindex n).symm i with a | a <;> rcases (blockReindex n).symm j with b | b <;> simp
private lemma blockPfMat_trace : (blockPfMat A B C D).trace = A.trace + D.trace := by
  simp only [trace, diag_apply, blockPfMat, submatrix_apply]
  rw [Equiv.sum_comp (blockReindex n).symm (fun x ↦ fromBlocks A B C D x x), Fintype.sum_sum_type]
  simp

/-- Inverse of the $2 \times 2$ block matrix $\begin{pmatrix}G & -I\\I & 0\end{pmatrix}$. -/
theorem inv_fromBlocks_G_neg_one (G : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ) :
    (Matrix.fromBlocks G (-1) 1 0)⁻¹ = Matrix.fromBlocks 0 1 (-1) G := by
  apply inv_eq_right_inv; rw [fromBlocks_multiply]; simp [fromBlocks_one]

/-- Block Pfaffian identity
$\mathrm{Pf}\begin{pmatrix} G & -I \\ I & 0 \end{pmatrix} = 1$ for skew-symmetric $G$. -/
theorem pfaffian_block_G_neg_one {G : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ} (hG : Gᵀ = -G) :
    (blockPfMat G (-1) 1 0).pfaffian = 1 := by
  let B := blockPfMat (1 : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ) 0 (-(1 / 2 : ℂ) • G) 1
  let J0 := blockPfMat (0 : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ) (-1) 1 0
  have hcong : Bᵀ * J0 * B = blockPfMat G (-1) 1 0 := by
    rw [blockPfMat_transpose, blockPfMat_mul, blockPfMat_mul]
    congr 1 <;> simp [transpose_smul, hG, smul_neg, ← add_smul]; norm_num
  have hJ0_tr : J0ᵀ = -J0 := by rw [blockPfMat_transpose, blockPfMat_neg]; simp
  have hB_det : B.det = 1 := by
    change ((fromBlocks 1 0 (-(1 / 2 : ℂ) • G) 1).reindex (blockReindex n) (blockReindex n)).det = 1
    rw [det_reindex_self, det_fromBlocks_zero₁₂, det_one, mul_one]
  have hJ0_pf : J0.pfaffian = 1 := by
    rw [show J0 = (J (Fin (4 * n)) ℂ).submatrix (blockReindex n).symm (blockReindex n).symm by
        simp [J0, blockPfMat, J], blockReindex, pfaffian_J_reindex]
    exact (show Even (4 * n + (4 * n).choose 2) by
      rw [Nat.choose_two_right]; exact ⟨2 * n + n * (4 * n - 1), by
        have : 4 * n * (4 * n - 1) = 2 * (2 * (n * (4 * n - 1))) := (by ring); omega⟩).neg_one_pow
  rw [← hcong, pfaffian_transpose_mul_mul hJ0_tr (isAlternating_complex hJ0_tr).diag_eq_zero,
    hB_det, hJ0_pf, mul_one]

private lemma pfaffian_block_perturb {G H₁ H₂ : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ}
    (hG : Gᵀ = -G) (h₁ : H₁ᵀ = -H₁) (h₂ : H₂ᵀ = -H₂) :
    ∃ R : Polynomial ℂ, ∀ t : ℂ, (blockPfMat (G + t • H₁) (-1) 1 (t • H₂)).pfaffian =
      1 + (t / 2) * (G * H₂).trace + (t ^ 2 / 8) * (G * H₂).trace ^ 2
        - (t ^ 2 / 4) * (G * H₂ * G * H₂).trace + (t ^ 2 / 2) * (H₁ * H₂).trace
        + t ^ 3 * R.eval t := by
  set A := blockPfMat G (-1) 1 0; set H := blockPfMat H₁ 0 0 H₂
  have hAtr : Aᵀ = -A := by rw [blockPfMat_transpose, blockPfMat_neg]; simp [hG]
  have hAdet : IsUnit A.det := by
    rw [← pfaffian_sq_eq_det hAtr (isAlternating_complex hAtr).diag_eq_zero,
      pfaffian_block_G_neg_one hG]; simp
  have hAinv : A⁻¹ = blockPfMat 0 1 (-1) G := by
    apply inv_eq_right_inv; rw [blockPfMat_mul]; simp [blockPfMat, fromBlocks_one]
  obtain ⟨R, hR⟩ := pfaffian_add_smul_poly_expansion hAtr hAdet
    (by rw [blockPfMat_transpose, blockPfMat_neg]; simp [h₁, h₂] : Hᵀ = -H)
  refine ⟨R, fun t ↦ ?_⟩; have h := hR t
  rw [pfaffian_block_G_neg_one hG, hAinv, blockPfMat_mul, blockPfMat_mul, blockPfMat_mul,
    blockPfMat_trace, blockPfMat_trace] at h
  simp only [zero_mul, mul_zero, one_mul, mul_one, neg_mul, mul_neg, add_mul, add_zero, zero_add,
    trace_zero, trace_add, trace_neg, trace_mul_comm H₂ H₁] at h
  rw [show blockPfMat (G + t • H₁) (-1) 1 (t • H₂) = A + t • H by rw [blockPfMat_add_smul]; simp, h]
  ring

/-- Second-order Pfaffian expansion of the first block factor. -/
theorem pfaffian_first_factor_expansion {G dh : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ}
    (hG : Gᵀ = -G) (hdh : dhᵀ = -dh) :
    ∃ R : Polynomial ℂ, ∀ t : ℂ, (blockPfMat G (-1) 1 ((t / 2 : ℂ) • dh)).pfaffian =
      1 + (t / 4) * (G * dh).trace + (t ^ 2 / 32) * (G * dh).trace ^ 2
        - (t ^ 2 / 16) * (G * dh * G * dh).trace + t ^ 3 * R.eval t := by
  obtain ⟨R, hR⟩ := pfaffian_block_perturb hG (by simp : (0 : Matrix _ _ ℂ)ᵀ = -0)
    (by simp [hdh] : ((1 / 2 : ℂ) • dh)ᵀ = -((1 / 2 : ℂ) • dh))
  refine ⟨R, fun t ↦ ?_⟩; have h := hR t
  simp only [smul_zero, add_zero, zero_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    trace_zero, trace_smul, smul_eq_mul] at h
  rw [show (t / 2 : ℂ) = t * (1 / 2 : ℂ) by ring]; linear_combination h

/-- Second-order Pfaffian expansion of the second block factor. -/
theorem pfaffian_second_factor_expansion {dh : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ}
    (hdh : dhᵀ = -dh) :
    ∃ R : Polynomial ℂ, ∀ t : ℂ, (blockPfMat (((Real.sqrt 2 : ℂ) / 4 * t) • dh) (-1) 1
        (((Real.sqrt 2 : ℂ) / 4 * t) • dh)).pfaffian =
      1 + (t ^ 2 / 16) * (dh * dh).trace + t ^ 3 * R.eval t := by
  set c : ℂ := (Real.sqrt 2 : ℂ) / 4 with hc_def
  have hc2 : c ^ 2 = (1 / 8 : ℂ) := by
    rw [hc_def]; linear_combination (by exact_mod_cast Real.sq_sqrt (by norm_num) :
      ((Real.sqrt 2 : ℂ)) ^ 2 = 2) / 16
  obtain ⟨R, hR⟩ := pfaffian_block_perturb (by simp : (0 : Matrix _ _ ℂ)ᵀ = -0)
    (by simp [hdh] : (c • dh)ᵀ = -(c • dh)) (by simp [hdh] : (c • dh)ᵀ = -(c • dh))
  refine ⟨R, fun t ↦ ?_⟩; have h := hR t
  simp only [zero_add, zero_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, trace_zero,
    trace_smul, smul_eq_mul] at h
  rw [mul_comm c t]; linear_combination h + (t ^ 2 / 2) * (dh * dh).trace * hc2

open Polynomial in
/-- Second-order product expansion of both block Pfaffian factors up to $O(t^3)$. -/
theorem pfaffian_product_expansion {G dh : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ}
    (hG : Gᵀ = -G) (hdh : dhᵀ = -dh) :
    ∃ R : Polynomial ℂ, ∀ t : ℂ, (blockPfMat G (-1) 1 ((t / 2 : ℂ) • dh)).pfaffian *
        (blockPfMat (((Real.sqrt 2 : ℂ) / 4 * t) • dh) (-1) 1
          (((Real.sqrt 2 : ℂ) / 4 * t) • dh)).pfaffian =
        1 + (t / 4) * (G * dh).trace + (t ^ 2 / 32) * (G * dh).trace ^ 2
          - (t ^ 2 / 16) * (G * dh * G * dh).trace + (t ^ 2 / 16) * (dh * dh).trace
          + t ^ 3 * R.eval t := by
  obtain ⟨R₁, hR₁⟩ := pfaffian_first_factor_expansion hG hdh
  obtain ⟨R₂, hR₂⟩ := pfaffian_second_factor_expansion hdh
  set a := (G * dh).trace; set b := (G * dh * G * dh).trace; set c := (dh * dh).trace
  refine ⟨R₁ * (C 1 + C (c / 16) * X ^ 2) + R₂ * (C 1 + C (a / 4) * X + C (a ^ 2 / 32 - b / 16) *
    X ^ 2) + R₁ * R₂ * X ^ 3 + C (a * c / 64) + C ((a ^ 2 / 32 - b / 16) * (c / 16)) * X,
    fun t ↦ by rw [hR₁ t, hR₂ t]; simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow,
      a, b, c]; ring⟩
end BlockPfaffian

/-! ### Section 4: Theorem 5.4 — Girsanov Drift $(w_i, \varepsilon_i)$-Independence -/
section Theorem54
variable [Fintype Γ] [DecidableEq Γ]

/-- Traces of the channel products $G D_j$, $G E_j$, and $G F_j$ for skew-symmetric $G$. -/
theorem trace_mul_chan (ν ε : ℂ) (j : Γ)
    {G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hG : Gᵀ = -G) :
    (Matrix.trace (G * chanD ν ε j) =
      2 * ν * (ε * subBlock G 0 .down 1 .down j j - subBlock G 0 .up 1 .up j j)) ∧
    (Matrix.trace (G * chanE ν ε j) =
      -2 * ν * (subBlock G 0 .up 1 .down j j + ε * subBlock G 0 .down 1 .up j j)) ∧
    (Matrix.trace (G * chanF ν ε j) =
      -2 * ν * (subBlock G 0 .up 0 .down j j + ε * subBlock G 1 .up 1 .down j j)) := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    conv_lhs => rw [block4_eta G]
    first | rw [chanD_eq] | rw [chanE_eq] | rw [chanF_eq]
    simp only [F, S, sb, Matrix.mul_smul, trace_smul, smul_eq_mul, ofFlavorBlocks_mul,
      trace_ofFlavorBlocks, ofSpinBlocks_mul, trace_ofSpinBlocks, mul_zero, zero_add, add_zero,
      mul_neg, trace_neg, trace_mul_unitDiag, subBlock_apply])
  · rw [skew_entry hG (0, .up, j) (1, .up, j), skew_entry hG (0, .down, j) (1, .down, j)]; ring
  · rw [skew_entry hG (0, .up, j) (1, .down, j), skew_entry hG (0, .down, j) (1, .up, j)]; ring
  · rw [skew_entry hG (0, .up, j) (0, .down, j), skew_entry hG (1, .up, j) (1, .down, j)]; ring

private lemma diag_block_cancel {f : Γ → ℂ} {A B : M Γ} {c₁ c₂ : ℂ}
    (h : ∀ j : Γ, c₁ * A j j - (1 / 2 : ℂ) * f j = c₂ * B j j) :
    c₁ • diagExtract A - (1 / 2 : ℂ) • ∑ j : Γ, f j • unitDiag (R := ℂ) j = c₂ • diagExtract B := by
  ext r s; by_cases hrs : r = s
  · subst hrs; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
      diagExtract_apply, unitDiag_apply, smul_eq_mul, ↓reduceIte, true_and, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ]; exact h r
  · simp [Matrix.sum_apply, diagExtract_apply, unitDiag_apply, hrs]

/-- Single-channel Girsanov cancellation identity producing $\nu^2 \varepsilon \, DG$. -/
theorem chan_girsanov_cancel {ν ε : ℂ} (hε : ε ^ 2 = 1)
    {G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hG : Gᵀ = -G) :
    (∑ j : Γ, chanD ν ε j * G * chanD ν ε j - (1 / 2 : ℂ) •
      ∑ j : Γ, Matrix.trace (G * chanD ν ε j) • chanD ν ε j = (ν ^ 2 * ε) • DG G) ∧
    (∑ j : Γ, chanE ν ε j * G * chanE ν ε j - (1 / 2 : ℂ) •
      ∑ j : Γ, Matrix.trace (G * chanE ν ε j) • chanE ν ε j = (ν ^ 2 * ε) • DG G) ∧
    (∑ j : Γ, chanF ν ε j * G * chanF ν ε j - (1 / 2 : ℂ) •
      ∑ j : Γ, Matrix.trace (G * chanF ν ε j) • chanF ν ε j = (ν ^ 2 * ε) • DG G) := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    first
    | (rw [(sum_chan_mul_G_mul_chan hε hG).1]
       simp_rw [(trace_mul_chan ν ε _ hG).1, D1G_eq, chanD_eq])
    | (rw [(sum_chan_mul_G_mul_chan hε hG).2.1]
       simp_rw [(trace_mul_chan ν ε _ hG).2.1, D2G_eq, chanE_eq])
    | (rw [(sum_chan_mul_G_mul_chan hε hG).2.2]
       simp_rw [(trace_mul_chan ν ε _ hG).2.2, D3G_eq, chanF_eq])
    simp only [DG_eq, F, S, db, smul_ofFlavorBlocks, smul_ofSpinBlocks, ofFlavorBlocks_sum,
      ofSpinBlocks_sum, sub_ofFlavorBlocks, sub_ofSpinBlocks, smul_zero, smul_neg, smul_smul,
      Finset.sum_const_zero, sub_zero, ← neg_smul]
    congr 1 <;> congr 1 <;> exact diag_block_cancel fun j ↦ by grind)

/-- Girsanov-transformed drift matrix `girsanovNewDrift` combinator over all three channels. -/
noncomputable def girsanovNewDrift (u : ℝ) (ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ)
    (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  ((u : ℂ) / 2) • ∑ j : Γ, (chanD ν₁ ε₁ j * G * chanD ν₁ ε₁ j + chanE ν₂ ε₂ j * G * chanE ν₂ ε₂ j +
      chanF ν₃ ε₃ j * G * chanF ν₃ ε₃ j) -
    ((u : ℂ) / 4) • ∑ j : Γ, (Matrix.trace (G * chanD ν₁ ε₁ j) • chanD ν₁ ε₁ j +
      Matrix.trace (G * chanE ν₂ ε₂ j) • chanE ν₂ ε₂ j +
      Matrix.trace (G * chanF ν₃ ε₃ j) • chanF ν₃ ε₃ j)

/-- Universality of the Girsanov drift: `girsanovNewDrift` equals $\frac{u}{2} DG$ independently
of $(w_m, \varepsilon_m)$. -/
theorem girsanovNewDrift_eq_DG (u : ℝ) {w₁ w₂ w₃ ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ}
    (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1) (hε₃ : ε₃ ^ 2 = 1)
    (hν₁ : ν₁ ^ 2 = w₁ * ε₁) (hν₂ : ν₂ ^ 2 = w₂ * ε₂) (hν₃ : ν₃ ^ 2 = w₃ * ε₃)
    (hw : w₁ + w₂ + w₃ = 1) {G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hG : Gᵀ = -G) :
    girsanovNewDrift u ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ G = ((u : ℂ) / 2) • DG G := by
  have h1 : ν₁ ^ 2 * ε₁ + ν₂ ^ 2 * ε₂ + ν₃ ^ 2 * ε₃ = 1 := by
    rw [hν₁, hν₂, hν₃]; linear_combination w₁ * hε₁ + w₂ * hε₂ + w₃ * hε₃ + hw
  rw [← one_smul ℂ (DG G), ← h1, add_smul, add_smul,
    ← (chan_girsanov_cancel (ν := ν₁) hε₁ hG).1, ← (chan_girsanov_cancel (ν := ν₂) hε₂ hG).2.1,
    ← (chan_girsanov_cancel (ν := ν₃) hε₃ hG).2.2, girsanovNewDrift]
  simp only [Finset.sum_add_distrib, smul_add, smul_sub, smul_smul,
    show (u : ℂ) / 2 * (1 / 2) = (u : ℂ) / 4 by ring]; abel

/-! ### Section 5: Theorem 5.5 — Remaining Exponential Is the Energy -/

/-- Quartic trace identity expressing $\mathrm{Tr}[G \cdot DG]$ in terms of sub-block entries. -/
theorem trace_mul_DG {G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hG : Gᵀ = -G) :
    Matrix.trace (G * DG G) =
      4 * ∑ j : Γ, (subBlock G 0 .up 1 .up j j * subBlock G 0 .down 1 .down j j
        - subBlock G 0 .up 1 .down j j * subBlock G 0 .down 1 .up j j
        - subBlock G 0 .up 0 .down j j * subBlock G 1 .up 1 .down j j) := by
  conv_lhs => arg 1; arg 1; rw [block4_eta G]
  simp only [DG_eq, F, S, db, sb, ofFlavorBlocks_mul, trace_ofFlavorBlocks, ofSpinBlocks_mul,
    trace_ofSpinBlocks, mul_zero, zero_add, add_zero, mul_neg, trace_add, trace_neg,
    trace_mul_diagExtract, subBlock_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [skew_entry hG (0, .up, j) (0, .down, j), skew_entry hG (1, .up, j) (1, .down, j),
    skew_entry hG (0, .up, j) (1, .up, j), skew_entry hG (0, .up, j) (1, .down, j),
    skew_entry hG (0, .down, j) (1, .up, j), skew_entry hG (0, .down, j) (1, .down, j)]; ring

/-- Simplification of `potentialV` to the Hubbard energy potential independent of
$(w_m, \varepsilon_m)$. -/
theorem potentialV_eq_simplified (ε : Matrix Γ Γ ℝ) (μ r s u : ℝ)
    {w₁ w₂ w₃ ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ}
    (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1) (hε₃ : ε₃ ^ 2 = 1)
    (hν₁ : ν₁ ^ 2 = w₁ * ε₁) (hν₂ : ν₂ ^ 2 = w₂ * ε₂) (hν₃ : ν₃ ^ 2 = w₃ * ε₃)
    (hw : w₁ + w₂ + w₃ = 1) {G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hG : Gᵀ = -G) :
    potentialV ε μ r s u ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ G =
      (Complex.I / 4) * Matrix.trace (G * h0Matrix ε μ r s)
      + ((u : ℂ) / 4) * ∑ j : Γ, (subBlock G 0 .up 1 .up j j * subBlock G 0 .down 1 .down j j
          - subBlock G 0 .up 1 .down j j * subBlock G 0 .down 1 .up j j
          - subBlock G 0 .up 0 .down j j * subBlock G 1 .up 1 .down j j) := by
  have hD := congrArg (fun M ↦ trace (G * M)) (chan_girsanov_cancel (ν := ν₁) hε₁ hG).1
  have hE := congrArg (fun M ↦ trace (G * M)) (chan_girsanov_cancel (ν := ν₂) hε₂ hG).2.1
  have hF := congrArg (fun M ↦ trace (G * M)) (chan_girsanov_cancel (ν := ν₃) hε₃ hG).2.2
  simp only [mul_sub, trace_sub, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_sum,
    trace_sum, ← mul_assoc, ← sq] at hD hE hF
  have hsum : (ν₁ ^ 2 * ε₁ + ν₂ ^ 2 * ε₂ + ν₃ ^ 2 * ε₃) * trace (G * DG G) = trace (G * DG G) := by
    rw [hν₁, hν₂, hν₃]; linear_combination (w₁ * hε₁ + w₂ * hε₂ + w₃ * hε₃ + hw) * trace (G * DG G)
  change (Complex.I / 4) * _ + ((u : ℂ) / 16) * _ - ((u : ℂ) / 32) * _ = _
  simp only [Finset.sum_add_distrib]
  linear_combination ((u : ℂ) / 16) * (hD + hE + hF + hsum + trace_mul_DG hG)
end Theorem54

/-! ### Section 6: Section 5.4 — $\tilde{G} = i G$ Rescaling and Energy Equivalence -/
section Section54Rescaling

/-- Homogeneity of the universal drift operator: $D(c G) = c\,DG$. -/
theorem DG_smul [DecidableEq Γ] (c : ℂ) (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    DG (c • G) = c • DG G := by
  ext ⟨f₁, σ₁, r⟩ ⟨f₂, σ₂, s⟩; fin_cases f₁ <;> fin_cases f₂ <;> cases σ₁ <;> cases σ₂ <;>
    by_cases hrs : r = s <;> simp [DG_eq, F, S, db, diagExtract_apply, hrs]

variable [Fintype Γ] [DecidableEq Γ]

/-- Rescaling $\tilde{G} = i G$ converts the untransformed Cayley step into
`mainSDEIncrement`. -/
theorem sde_rescale_I_smul (dt su u : ℂ) (h₀ dB G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    Complex.I • ((1 / 2 : ℂ) •
        ((1 - G) * (Complex.I • (dt • h₀) + Complex.I • (su • dB) + ((u * dt / 2 : ℂ) • DG G))
          * (1 + G))) =
      mainSDEIncrement (Complex.I • G)
        (-(dt • h₀) + ((u * dt / 2 : ℂ) • DG (Complex.I • G)) - su • dB) := by
  set Gt := Complex.I • G
  change _ = (1 / 2 : ℂ) • ((Gt - Complex.I • 1) * _ * (Gt + Complex.I • 1))
  have h1 : (1 : MM Γ) - G = Complex.I • (Gt - Complex.I • 1) ∧
      (1 : MM Γ) + G = (-Complex.I) • (Gt + Complex.I • 1) := by
    constructor <;> (simp only [Gt, smul_sub, smul_add, smul_smul, neg_mul, Complex.I_mul_I,
      neg_one_smul, neg_neg, one_smul]; abel)
  rw [h1.1, h1.2, show -(dt • h₀) + ((u * dt / 2 : ℂ) • DG Gt) - su • dB =
      Complex.I • (Complex.I • (dt • h₀) + Complex.I • (su • dB) + ((u * dt / 2 : ℂ) • DG G)) by
    rw [DG_smul]; simp only [smul_add, smul_smul, ← mul_assoc, Complex.I_mul_I, neg_one_mul,
      neg_smul, show Complex.I * (u * dt / 2) = u * dt / 2 * Complex.I by ring]; abel]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1; linear_combination -(1 / 2 : ℂ) * Complex.I * Complex.I_mul_I

/-- Trace identity relating $\mathrm{Tr}[\tilde{G} h_0]$ to the quadratic single-particle trace
in `energyW`. -/
theorem trace_mul_h0Matrix {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (μ r s : ℝ)
    {Gt : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hGt : Gtᵀ = -Gt) :
    let εC := ε.map (algebraMap ℝ ℂ) - (μ : ℂ) • (1 : Matrix Γ Γ ℂ)
    Matrix.trace (Gt * h0Matrix ε μ r s) =
      -2 * Matrix.trace (εC * (subBlock Gt 0 .up 1 .up + subBlock Gt 0 .down 1 .down)
          + ((s + r : ℝ) : ℂ) • subBlock Gt 0 .down 1 .up
          + ((s - r : ℝ) : ℂ) • subBlock Gt 0 .up 1 .down) := by
  intro εC; set A := (h0UpperReal ε μ r s).map (algebraMap ℝ ℂ)
  have htr : trace (Gt * h0Matrix ε μ r s) = -2 * trace (Aᵀ * flavorBlock Gt 0 1) := by
    set B := flavorBlock Gt 0 1
    change trace (Gt * F 0 A (-Aᵀ) 0) = _
    conv_lhs => arg 1; arg 1; rw [show Gt = F (flavorBlock Gt 0 0) B (flavorBlock Gt 1 0)
      (flavorBlock Gt 1 1) by ext ⟨f₁, p⟩ ⟨f₂, q⟩; fin_cases f₁ <;> fin_cases f₂ <;> rfl]
    rw [ofFlavorBlocks_mul, trace_ofFlavorBlocks, show flavorBlock Gt 1 0 = -Bᵀ by
      ext ⟨σ, i⟩ ⟨τ, j⟩; exact skew_entry hGt (0, τ, j) (1, σ, i)]
    simp only [mul_zero, zero_add, add_zero, mul_neg, neg_mul, trace_neg]
    rw [trace_mul_comm B Aᵀ, show trace (Bᵀ * A) = trace (Aᵀ * B) by
      rw [← trace_transpose, transpose_mul, transpose_transpose]]; ring
  have hU : h0UpperReal ε μ r s =
      ofSpinBlocks (ε - μ • 1) ((s - r) • 1) ((s + r) • 1) (ε - μ • 1) := rfl
  have hAT : Aᵀ = S εC (((s + r : ℝ) : ℂ) • 1) (((s - r : ℝ) : ℂ) • 1) εC := by
    ext ⟨σ, i⟩ ⟨τ, j⟩; have hεij : ε j i = ε i j := congrFun (congrFun hε i) j
    cases σ <;> cases τ <;> by_cases hij : i = j <;> simp [A, εC, S, hU, hεij, hij, eq_comm]
  rw [htr, hAT, show flavorBlock Gt 0 1 = S (sb Gt 0 .up 1 .up) (sb Gt 0 .up 1 .down)
      (sb Gt 0 .down 1 .up) (sb Gt 0 .down 1 .down) by
        ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> rfl, ofSpinBlocks_mul, trace_ofSpinBlocks]
  simp only [sb, mul_add, trace_add, Matrix.smul_mul, one_mul]; ring

/-- Energy potential correspondence $W(\tilde{G}) = -V(-i\tilde{G})$ under $\tilde{G}^T =
-\tilde{G}$. -/
theorem energyW_eq_neg_potentialV {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (μ r s u : ℝ)
    {w₁ w₂ w₃ ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ}
    (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1) (hε₃ : ε₃ ^ 2 = 1)
    (hν₁ : ν₁ ^ 2 = w₁ * ε₁) (hν₂ : ν₂ ^ 2 = w₂ * ε₂) (hν₃ : ν₃ ^ 2 = w₃ * ε₃)
    (hw : w₁ + w₂ + w₃ = 1) {Gt : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hGt : Gtᵀ = -Gt) :
    energyW ε μ r s u Gt = -potentialV ε μ r s u ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (-Complex.I • Gt) := by
  have hG : (-Complex.I • Gt)ᵀ = -(-Complex.I • Gt) := by rw [transpose_smul, hGt, smul_neg]
  rw [potentialV_eq_simplified ε μ r s u hε₁ hε₂ hε₃ hν₁ hν₂ hν₃ hw hG,
    Matrix.smul_mul, trace_smul, smul_eq_mul, trace_mul_h0Matrix hε μ r s hGt]
  change (1 / 2 : ℂ) * trace _ + ((u : ℂ) / 4) * _ = _
  have hsub (f₁ f₂ : Fin 2) (σ₁ σ₂ : Spin) (j : Γ) :
      subBlock (-Complex.I • Gt) f₁ σ₁ f₂ σ₂ j j = -Complex.I * subBlock Gt f₁ σ₁ f₂ σ₂ j j := rfl
  have hq (a b c d e f : ℂ) : (-Complex.I * a) * (-Complex.I * b) - (-Complex.I * c) *
      (-Complex.I * d) - (-Complex.I * e) * (-Complex.I * f) = -(a * b - c * d - e * f) := by
    linear_combination (a * b - c * d - e * f) * Complex.I_sq
  simp_rw [hsub, hq, Finset.sum_neg_distrib]; ring_nf; rw [Complex.I_sq]; ring
end Section54Rescaling
end BlockCalculus
end Papers.arxiv_2511_13581
