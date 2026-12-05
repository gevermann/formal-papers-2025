module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Michael Griffin, Ken
   Ono, "Some topological genera and Jacobi forms", arXiv:2502.02432,
   https://arxiv.org/abs/2502.02432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.WeierstrassSigma
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform

/-!
# Jacobi Triple Product, Quasi-Period Evaluation, and Gaussian Lattice Benchmarks

This module establishes the theta-product, Weierstrass quasi-period, Weierstrass $\sigma$-function,
and $\tau = i$ benchmark identities needed in the formalization of
*Some topological genera and Jacobi forms* (`arXiv:2502.02432`), using only standard Lean axioms:

1. **Shifted Jacobi theta product identity (`jacobiTheta₂_shift_div_eta_pow_three`)**: expresses
   $e^{\pi i z} e^{\pi i \tau / 4} \theta(z + (1 + \tau)/2, \tau) / \eta(\tau)^3$ as an infinite
   $q$-product via the Jacobi triple product and Jacobi's derivative identity
   $\vartheta'(\tau, 0) = -2\pi\,\eta(\tau)^3$.
2. **Quasi-period evaluation and Weierstrass $\sigma$ product formula (`quasiPeriod_one_eq_G2`,
   `quasiPeriod_one_eq_pi_sq_div_three_mul_E2`, `weierstrassSigma_periodPair_eq_tprod`)**:
   identifies the Weierstrass quasi-period $\eta_2(\tau)$ of $1 \in \mathbb{Z}\tau + \mathbb{Z}$
   with `EisensteinSeries.G2 τ` and $\frac{\pi^2}{3} E_2(\tau)$, and derives the infinite
   $q$-product formula for $\sigma_{\Lambda_\tau}(z)$.
3. **Gaussian lattice values at $\tau = i$ (`G2_I`, `E2_I`, `E2_I_ne_zero`)**: evaluates
   $G_2(i) = \pi$ and $E_2(i) = 3/\pi \neq 0$ from the $S$-transformation of $G_2$.

## Main declarations

* `Papers.arxiv_2502_02432.jacobiTheta₂_shift_div_eta_pow_three`: shifted `jacobiTheta₂`
  quotient by $\eta(\tau)^3$ as an infinite $q$-product.
* `Papers.arxiv_2502_02432.quasiPeriod_one_eq_G2`,
  `Papers.arxiv_2502_02432.quasiPeriod_one_eq_pi_sq_div_three_mul_E2`: Weierstrass quasi-period
  identification $\eta_2(\tau) = G_2(\tau) = \frac{\pi^2}{3} E_2(\tau)$.
* `Papers.arxiv_2502_02432.weierstrassSigma_periodPair_eq_tprod`: infinite $q$-product
  representation of `PeriodPair.weierstrassSigma` on $\mathbb{Z}\tau + \mathbb{Z}$.
* `Papers.arxiv_2502_02432.G2_I`, `Papers.arxiv_2502_02432.E2_I`,
  `Papers.arxiv_2502_02432.E2_I_ne_zero`: Gaussian lattice evaluations at $\tau = i$.

## Source correspondence

Supports Section 1 and Section 2.1 (Propositions 2.1 and 2.2 and the weight-$2$ Eisenstein bridges)
of `GenusJacobi_Revision.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_02432

noncomputable section

open Complex Filter PeriodPair Set Topology
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Real UpperHalfPlane

/-! ### 1. Jacobi Triple Product for `jacobiOddTheta` and Jacobi's Derivative Identity -/

private lemma qTheta_eq_qPochhammerInf_mul {q w : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qTheta q w = TauCeti.qPochhammerInf w q * TauCeti.qPochhammerInf (q / w) q := by
  rw [TauCeti.qTheta_eq_mul_tprod_mul_tprod hq w, QSeries.qPochhammerInf_eq_tprod w hq,
    QSeries.qPochhammerInf_eq_tprod (q / w) hq]
  have hm : Multipliable fun n : ℕ ↦ 1 - w * q ^ (n + 1) := by
    refine (TauCeti.multipliable_one_sub_pow_mul hq w).congr fun n ↦ ?_
    rw [mul_comm]
  have h1 : (∏' n : ℕ, (1 - w * q ^ n)) = (1 - w) * ∏' n : ℕ, (1 - q ^ (n + 1) * w) := by
    rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - w * q ^ n) hm, pow_zero, mul_one]
    exact congrArg ((1 - w) * ·) (tprod_congr fun n ↦ by ring)
  have h2 : (∏' n : ℕ, (1 - q / w * q ^ n)) = ∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹) :=
    tprod_congr fun n ↦ by rw [div_eq_mul_inv, pow_succ']; ring
  rw [h1, h2, mul_assoc]

private lemma hasProd_div_aux {f g : ℕ → ℂ} {A B : ℂ} (hf : HasProd f A) (hg : HasProd g B)
    (hB : B ≠ 0) : HasProd (fun n : ℕ ↦ f n / g n) (A / B) := by
  have hf' : Tendsto (fun s : Finset ℕ ↦ ∏ n ∈ s, f n) atTop (𝓝 A) := hf
  have hg' : Tendsto (fun s : Finset ℕ ↦ ∏ n ∈ s, g n) atTop (𝓝 B) := hg
  exact (hf'.div hg' hB).congr fun _ ↦ (Finset.prod_div_distrib f g).symm

private lemma tprod_div_of_multipliable {f g : ℕ → ℂ} (hf : Multipliable f)
    (hg : Multipliable g) (hg0 : ∏' n : ℕ, g n ≠ 0) :
    (∏' n : ℕ, f n / g n) = (∏' n : ℕ, f n) / (∏' n : ℕ, g n) :=
  (hasProd_div_aux hf.hasProd hg.hasProd hg0).tprod_eq

private lemma cexp_pi_div_two_mul_I : cexp (π * Complex.I / 2) = Complex.I := by
  rw [show π * Complex.I / 2 = ((π / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma eta_pow_three_eq (τ : ℍ) :
    ModularForm.eta τ ^ 3 = cexp (π * Complex.I * (τ : ℂ) / 4) *
      (∏' n : ℕ, (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1))) ^ 3 := by
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod (τ : ℂ), mul_pow]
  have hexp :
      cexp (2 * π * Complex.I * (τ : ℂ) / 24) ^ 3 = cexp (π * Complex.I * (τ : ℂ) / 4) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp]

private lemma jacobiOddTheta_eq_qTheta (τ : ℍ) (z : ℂ) :
    τ.jacobiOddTheta z =
      -Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) *
        (∏' n : ℕ, (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1))) *
        TauCeti.qTheta (cexp (2 * π * Complex.I * (τ : ℂ))) (cexp (2 * π * Complex.I * z)) := by
  set q : ℂ := cexp (2 * π * Complex.I * (τ : ℂ))
  set u : ℂ := cexp (2 * π * Complex.I * z)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one τ
  have hu_inv : u⁻¹ ≠ 0 := inv_ne_zero (Complex.exp_ne_zero _)
  have hsum := (Equiv.neg ℤ).hasSum_iff.mpr (τ.hasSum_jacobiOddTheta z)
  have hjtp := (QCalculus.hasSum_jacobi_triple_product hq hu_inv).mul_left
    (Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * z))
  have hterm : ∀ m : ℤ,
      ((fun n : ℤ ↦ cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
          2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (z + 1 / 2))) ∘ ⇑(Equiv.neg ℤ)) m =
        Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * z) *
          ((-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2) * (u⁻¹) ^ m) := fun m ↦ by
    change cexp (π * Complex.I * (((-m : ℤ) : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
        2 * π * Complex.I * (((-m : ℤ) : ℂ) + 1 / 2) * (z + 1 / 2)) = _
    have hevenC : (2 : ℂ) * ((m * (m - 1) / 2 : ℤ) : ℂ) = (m : ℂ) * ((m : ℂ) - 1) := by
      exact_mod_cast Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self m))
    have hI : cexp (π * Complex.I / 2 + (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * z)) =
        Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * z) := by
      rw [Complex.exp_add, cexp_pi_div_two_mul_I]
    have hsign : (-1 : ℂ) ^ m = cexp ((m : ℂ) * (-(π * Complex.I))) := by
      rw [Complex.exp_int_mul, Complex.exp_neg_pi_mul_I]
    have hqm : q ^ (m * (m - 1) / 2) =
        cexp (((m * (m - 1) / 2 : ℤ) : ℂ) * (2 * π * Complex.I * (τ : ℂ))) := by
      rw [Complex.exp_int_mul]
    have hum : (u⁻¹) ^ m = cexp ((m : ℂ) * (-2 * π * Complex.I * z)) := by
      rw [Complex.exp_int_mul, show u⁻¹ = cexp (-2 * π * Complex.I * z) by
        dsimp [u]; rw [← Complex.exp_neg]; congr 1; ring]
    rw [← hI, hsign, hqm, hum]
    simp only [← mul_assoc, ← Complex.exp_add, Int.cast_neg]
    congr 1
    linear_combination -π * Complex.I * (τ : ℂ) * hevenC
  rw [hsum.unique (hjtp.congr_fun hterm), mul_assoc (TauCeti.qPochhammerInf q q),
    ← qTheta_eq_qPochhammerInf_mul hq, QSeries.qPochhammerInf_self_eq_tprod hq]
  have hsymm : cexp (π * Complex.I * z) * TauCeti.qTheta q u⁻¹ =
      -cexp (-π * Complex.I * z) * TauCeti.qTheta q u := by
    rw [TauCeti.qTheta_def, TauCeti.qTheta_def, inv_inv,
      tprod_congr fun n ↦ mul_comm (1 - q ^ (n + 1) * u⁻¹) (1 - q ^ (n + 1) * u),
      ← mul_assoc, ← mul_assoc]
    congr 1
    have h1 : cexp (π * Complex.I * z) * u⁻¹ = cexp (-π * Complex.I * z) := by
      rw [show u⁻¹ = cexp (-2 * π * Complex.I * z) by
        dsimp [u]; rw [← Complex.exp_neg]; congr 1; ring, ← Complex.exp_add]
      congr 1
      ring
    have h2 : cexp (-π * Complex.I * z) * u = cexp (π * Complex.I * z) := by
      dsimp [u]
      rw [← Complex.exp_add]
      congr 1
      ring
    linear_combination -h1 - h2
  have hs1 : cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * z) =
      cexp (π * Complex.I * (τ : ℂ) / 4) * cexp (π * Complex.I * z) := Complex.exp_add _ _
  have hs2 : cexp (π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) =
      cexp (π * Complex.I * (τ : ℂ) / 4) * cexp (-π * Complex.I * z) := by
    rw [sub_eq_add_neg, Complex.exp_add]
    congr 2
    ring
  calc Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * z) *
        ((∏' n : ℕ, (1 - q ^ (n + 1))) * TauCeti.qTheta q u⁻¹)
      = Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4) * (∏' n : ℕ, (1 - q ^ (n + 1))) *
          (cexp (π * Complex.I * z) * TauCeti.qTheta q u⁻¹) := by rw [hs1]; ring
    _ = -Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) *
          (∏' n : ℕ, (1 - q ^ (n + 1))) * TauCeti.qTheta q u := by rw [hsymm, hs2]; ring

private lemma jacobiOddTheta_eq_eta_pow_three_mul (τ : ℍ) (z : ℂ) :
    τ.jacobiOddTheta z =
      Complex.I * ModularForm.eta τ ^ 3 * (cexp (π * Complex.I * z) - cexp (-π * Complex.I * z)) *
        ∏' n : ℕ,
          ((1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) *
            (1 - cexp (-2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) /
              (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) ^ 2) := by
  set q : ℂ := cexp (2 * π * Complex.I * (τ : ℂ))
  set u : ℂ := cexp (2 * π * Complex.I * z)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one τ
  have hP_ne : ∏' n : ℕ, (1 - q ^ (n + 1)) ≠ 0 := TauCeti.tprod_one_sub_pow_ne_zero hq
  have hu_inv : cexp (-2 * π * Complex.I * z) = u⁻¹ := by
    dsimp [u]
    rw [← Complex.exp_neg]
    congr 1
    ring
  have hm_num : Multipliable fun n : ℕ ↦
      (1 - u * q ^ (n + 1)) * (1 - cexp (-2 * π * Complex.I * z) * q ^ (n + 1)) := by
    rw [hu_inv]
    exact (TauCeti.multipliable_qTheta hq u).congr fun n ↦ by ring
  have hm_den : Multipliable fun n : ℕ ↦ (1 - q ^ (n + 1)) ^ 2 := by
    simpa only [sq] using
      (ModularForm.multipliable_one_sub_pow hq).mul (ModularForm.multipliable_one_sub_pow hq)
  have hden_eq : (∏' n : ℕ, (1 - q ^ (n + 1)) ^ 2) = (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 :=
    (ModularForm.multipliable_one_sub_pow hq).tprod_pow 2
  rw [jacobiOddTheta_eq_qTheta, eta_pow_three_eq τ,
    tprod_div_of_multipliable hm_num hm_den (hden_eq ▸ pow_ne_zero 2 hP_ne),
    hden_eq, TauCeti.qTheta_def]
  change -Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) *
      (∏' n : ℕ, (1 - q ^ (n + 1))) *
      ((1 - u) * ∏' n : ℕ, (1 - q ^ (n + 1) * u) * (1 - q ^ (n + 1) * u⁻¹)) =
    Complex.I * (cexp (π * Complex.I * (τ : ℂ) / 4) * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 3) *
      (cexp (π * Complex.I * z) - cexp (-π * Complex.I * z)) *
      ((∏' n : ℕ, (1 - u * q ^ (n + 1)) * (1 - cexp (-2 * π * Complex.I * z) * q ^ (n + 1))) /
        (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2)
  rw [show (∏' n : ℕ, (1 - u * q ^ (n + 1)) * (1 - cexp (-2 * π * Complex.I * z) * q ^ (n + 1))) =
      ∏' n : ℕ, (1 - q ^ (n + 1) * u) * (1 - q ^ (n + 1) * u⁻¹) by
    rw [hu_inv]; exact tprod_congr fun n ↦ by ring]
  set P : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))
  set Q : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1) * u) * (1 - q ^ (n + 1) * u⁻¹)
  set Eτ : ℂ := cexp (π * Complex.I * (τ : ℂ) / 4)
  set Ez : ℂ := cexp (π * Complex.I * z)
  set Emz : ℂ := cexp (-π * Complex.I * z)
  have hexp1 : cexp (π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) = Eτ * Emz := by
    dsimp [Eτ, Emz]
    rw [sub_eq_add_neg, Complex.exp_add]
    congr 2
    ring
  have hexp2 : Emz * u = Ez := by
    dsimp [Emz, Ez, u]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hP2 : P ^ 3 * (Q / P ^ 2) = P * Q := by field_simp [hP_ne]
  rw [hexp1]
  calc -Complex.I * (Eτ * Emz) * P * ((1 - u) * Q)
      = Complex.I * Eτ * (P * Q) * (Emz * u - Emz) := by ring
    _ = Complex.I * (Eτ * P ^ 3) * (Ez - Emz) * (Q / P ^ 2) := by rw [← hP2, hexp2]; ring

/-- Shifted `jacobiTheta₂` product identity: for $q = e^{2\pi i \tau}$ and $u = e^{2\pi i z}$,
$\frac{e^{\pi i z} e^{\pi i \tau / 4} \theta(z + (1 + \tau)/2, \tau)}{\eta(\tau)^3} =
(e^{\pi i z} - e^{-\pi i z}) \prod_{n=1}^{\infty}
\frac{(1 - u q^n)(1 - u^{-1} q^n)}{(1 - q^n)^2}$. -/
theorem jacobiTheta₂_shift_div_eta_pow_three (τ : ℍ) (z : ℂ) :
    cexp (π * Complex.I * z) * cexp (π * Complex.I * (τ : ℂ) / 4) *
        jacobiTheta₂ (z + (1 + (τ : ℂ)) / 2) τ / ModularForm.eta τ ^ 3 =
      (cexp (π * Complex.I * z) - cexp (-π * Complex.I * z)) *
        ∏' n : ℕ,
          ((1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) *
            (1 - cexp (-2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) /
              (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) ^ 2) := by
  have heta : ModularForm.eta (τ : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (ModularForm.eta_ne_zero τ.2)
  have hrel : -Complex.I * τ.jacobiOddTheta z =
      cexp (π * Complex.I * z) * cexp (π * Complex.I * (τ : ℂ) / 4) *
        jacobiTheta₂ (z + (1 + (τ : ℂ)) / 2) τ := by
    rw [jacobiOddTheta_def]
    have hexp : Complex.I * (cexp (π * Complex.I * z) * cexp (π * Complex.I * (τ : ℂ) / 4)) =
        cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 / 2)) := by
      calc Complex.I * (cexp (π * Complex.I * z) * cexp (π * Complex.I * (τ : ℂ) / 4))
          = cexp (π * Complex.I / 2) *
              (cexp (π * Complex.I * z) * cexp (π * Complex.I * (τ : ℂ) / 4)) := by
              rw [cexp_pi_div_two_mul_I]
        _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [← hexp]
    linear_combination
      -(cexp (π * Complex.I * z) * cexp (π * Complex.I * (τ : ℂ) / 4) *
        jacobiTheta₂ (z + (1 + (τ : ℂ)) / 2) τ) * Complex.I_sq
  rw [← hrel, jacobiOddTheta_eq_eta_pow_three_mul]
  set R : ℂ := (cexp (π * Complex.I * z) - cexp (-π * Complex.I * z)) *
    ∏' n : ℕ,
      ((1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) *
        (1 - cexp (-2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) /
          (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) ^ 2)
  set E3 : ℂ := ModularForm.eta (τ : ℂ) ^ 3
  rw [show Complex.I * E3 * (cexp (π * Complex.I * z) - cexp (-π * Complex.I * z)) * _ =
    Complex.I * E3 * R by rw [mul_assoc]]
  rw [show -Complex.I * (Complex.I * E3 * R) = E3 * R by linear_combination -E3 * R * Complex.I_sq,
    mul_div_cancel_left₀ R heta]

private lemma hasDerivAt_jacobiOddTheta_zero (τ : ℍ) :
    HasDerivAt τ.jacobiOddTheta (-2 * π * ModularForm.eta τ ^ 3) 0 := by
  set q : ℂ := cexp (2 * π * Complex.I * (τ : ℂ))
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one τ
  let A : ℂ → ℂ := fun z ↦
    -Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) *
      ∏' n : ℕ, (1 - q ^ (n + 1))
  let B : ℂ → ℂ := fun z ↦ TauCeti.qTheta q (cexp (2 * π * Complex.I * z))
  have hA : DifferentiableAt ℂ A 0 :=
    ((((differentiableAt_const _).sub ((differentiableAt_id).const_mul _)).cexp).const_mul _).mul
      (differentiableAt_const _)
  have hB : HasDerivAt B (-(2 * π * Complex.I) * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2) 0 :=
    TauCeti.hasDerivAt_qTheta_exp_zero hq
  have hprod := (hA.hasDerivAt.fun_mul hB).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ jacobiOddTheta_eq_qTheta τ z)
  refine hprod.congr_deriv ?_
  have hB0 : B 0 = 0 := by simp [B]
  rw [hB0, mul_zero, zero_add, eta_pow_three_eq τ]
  dsimp [A, q]
  simp only [mul_zero, sub_zero]
  linear_combination
    2 * (π : ℂ) * cexp (π * Complex.I * (τ : ℂ) / 4) *
      (∏' n : ℕ, (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1))) ^ 3 * Complex.I_sq

private lemma deriv_jacobiOddTheta_zero (τ : ℍ) :
    deriv τ.jacobiOddTheta 0 = -2 * π * ModularForm.eta τ ^ 3 :=
  (hasDerivAt_jacobiOddTheta_zero τ).deriv

/-! ### 2. Quasi-Period Evaluation `η₂(τ) = G₂(τ)` and the `σ`–`ϑ` Formula -/

private lemma tendsto_finset_Icc_int_atTop :
    Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop :=
  tendsto_atTop_finset_of_monotone
    (fun _ _ _ _ hx ↦ by rw [Finset.mem_Icc] at hx ⊢; omega)
    (fun m ↦ ⟨m.natAbs, by rw [Finset.mem_Icc]; omega⟩)

private lemma cot_half_sub_add_cot_half_add (w : ℂ) :
    Complex.cot (π * (1 / 2 - w)) + Complex.cot (π * (1 / 2 + w)) = 0 := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin,
    show π * (1 / 2 - w) = π / 2 - π * w by ring,
    show π * (1 / 2 + w) = π / 2 + π * w by ring,
    Complex.cos_sub, Complex.sin_sub, Complex.cos_add, Complex.sin_add,
    Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  simp [← add_div]

/-- Evaluation of the Weierstrass quasi-period $\eta_2(\tau)$: for every $\tau \in \mathbb{H}$,
the quasi-period of $1 \in \mathbb{Z}\tau + \mathbb{Z}$ equals the weight-$2$ Eisenstein series
`EisensteinSeries.G2 τ`. -/
theorem quasiPeriod_one_eq_G2 (τ : ℍ) :
    τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ = EisensteinSeries.G2 τ := by
  have hη : τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ =
      2 * τ.periodPair.weierstrassZeta (1 / 2) := by
    simpa using τ.periodPair.quasiPeriod_eq_two_mul_weierstrassZeta
      ⟨1, τ.one_mem_lattice_periodPair⟩
  have hhalf : (1 : ℂ) / 2 ∉ τ.periodPair.lattice := by
    simpa using τ.periodPair.ω₂_div_two_notMem_lattice
  set g : ℤ → ℂ := fun m ↦
    2 * (π * Complex.cot (π * (1 / 2 - m * (τ : ℂ))) + π * Complex.cot (π * (m * (τ : ℂ))) +
      1 / 2 * TauCeti.UpperHalfPlane.rowSum (m * (τ : ℂ)))
  have hlim1 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m) atTop
      (𝓝 (2 * τ.periodPair.weierstrassZeta (1 / 2))) :=
    ((hasSum_weierstrassZeta_periodPair_rows τ hhalf).mul_left 2).comp tendsto_finset_Icc_int_atTop
  have hpair : ∀ m : ℤ, g m + g (-m) = 2 * EisensteinSeries.e2Summand m τ := fun m ↦ by
    dsimp [g]
    have hcot1 : Complex.cot (π * (1 / 2 - (-m : ℤ) * (τ : ℂ))) =
        Complex.cot (π * (1 / 2 + m * (τ : ℂ))) := by congr 1; push_cast; ring
    have hcot2 : Complex.cot (π * ((-m : ℤ) * (τ : ℂ))) = -Complex.cot (π * (m * (τ : ℂ))) := by
      rw [Int.cast_neg, neg_mul, mul_neg, Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin,
        Complex.cos_neg, Complex.sin_neg, div_neg]
    have hrow : TauCeti.UpperHalfPlane.rowSum ((-m : ℤ) * (τ : ℂ)) =
        TauCeti.UpperHalfPlane.rowSum (m * (τ : ℂ)) := by
      rw [Int.cast_neg, neg_mul, TauCeti.UpperHalfPlane.rowSum_neg]
    have he2 : TauCeti.UpperHalfPlane.rowSum (m * (τ : ℂ)) = EisensteinSeries.e2Summand m τ := by
      rw [TauCeti.UpperHalfPlane.rowSum_def]
      exact tsum_congr fun n ↦ by simp [EisensteinSeries.eisSummand, zpow_neg, zpow_ofNat, one_div]
    rw [hcot1, hcot2, hrow, he2]
    linear_combination 2 * (π : ℂ) * cot_half_sub_add_cot_half_add (m * (τ : ℂ))
  have hsum_eq : ∀ N : ℕ, (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m) =
      ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), EisensteinSeries.e2Summand m τ := fun N ↦ by
    have hrefl : (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g (-m)) =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m :=
      Finset.sum_bij (fun m _ ↦ -m) (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
        (fun _ _ _ _ h ↦ neg_inj.mp h)
        (fun m hm ↦ ⟨-m, by rw [Finset.mem_Icc] at hm ⊢; omega, neg_neg m⟩) fun _ _ ↦ rfl
    refine mul_left_cancel₀ two_ne_zero ?_
    calc 2 * (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m)
        = (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m) +
            ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g (-m) := by rw [hrefl, two_mul]
      _ = ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (g m + g (-m)) := Finset.sum_add_distrib.symm
      _ = 2 * ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), EisensteinSeries.e2Summand m τ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ hpair m
  have hlim2 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      EisensteinSeries.e2Summand m τ) atTop (𝓝 (EisensteinSeries.G2 τ)) := by
    have hs := EisensteinSeries.hasSum_e2Summand_symmetricIcc τ
    rw [← EisensteinSeries.G2_eq_tsum_cexp] at hs
    simpa only [HasSum, SummationFilter.symmetricIcc_eq_map_Icc_nat, tendsto_map'_iff,
      Function.comp_def] using hs
  rw [hη]
  exact tendsto_nhds_unique hlim1 (hlim2.congr fun N ↦ (hsum_eq N).symm)

/-- Expression of the quasi-period $\eta_2(\tau)$ in terms of the normalized weight-$2$ Eisenstein
series $E_2(\tau)$: $\eta_2(\tau) = \frac{\pi^2}{3}\,E_2(\tau)$. -/
theorem quasiPeriod_one_eq_pi_sq_div_three_mul_E2 (τ : ℍ) :
    τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ =
      (π ^ 2 / 3) * EisensteinSeries.E2 τ := by
  rw [quasiPeriod_one_eq_G2]
  simp only [EisensteinSeries.E2, Pi.smul_apply, smul_eq_mul, riemannZeta_two]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring

private lemma weierstrassSigma_periodPair_eq (τ : ℍ) (z : ℂ) :
    τ.periodPair.weierstrassSigma z =
      cexp (EisensteinSeries.G2 τ / 2 * z ^ 2) *
        (-τ.jacobiOddTheta z / (2 * π * ModularForm.eta τ ^ 3)) := by
  have hpos : 0 < τ.periodPair.orientedArea := by
    rw [PeriodPair.orientedArea_periodPair]
    exact τ.im_pos
  rw [τ.periodPair.weierstrassSigma_eq_of_orientedArea_pos hpos z]
  dsimp only
  have hτ : (⟨τ.periodPair.ω₁ / τ.periodPair.ω₂,
      (τ.periodPair.orientedArea_pos_iff).mp hpos⟩ : ℍ) = τ := by ext; simp
  have hq : τ.periodPair.quasiPeriod ⟨τ.periodPair.ω₂, τ.periodPair.ω₂_mem_lattice⟩ =
      EisensteinSeries.G2 τ := by
    rw [← quasiPeriod_one_eq_G2]
    congr 1
    ext
    exact periodPair_ω₂ τ
  rw [hτ, hq, periodPair_ω₂, deriv_jacobiOddTheta_zero]
  simp only [mul_one, div_one, one_mul]
  set E : ℂ := cexp (EisensteinSeries.G2 τ / 2 * z ^ 2)
  set Th : ℂ := τ.jacobiOddTheta z
  set D : ℂ := ModularForm.eta (τ : ℂ) ^ 3
  have heta : D ≠ 0 := pow_ne_zero 3 (ModularForm.eta_ne_zero τ.2)
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [heta, hpi]

private lemma weierstrassSigma_periodPair_eq_jacobiTheta₂ (τ : ℍ) (z : ℂ) :
    τ.periodPair.weierstrassSigma z =
      (2 * π * Complex.I)⁻¹ *
        cexp (-EisensteinSeries.G2 τ / (8 * π ^ 2) * (2 * π * Complex.I * z) ^ 2) *
        (cexp (π * Complex.I * z) * cexp (π * Complex.I * (τ : ℂ) / 4) *
          jacobiTheta₂ (z + (1 + (τ : ℂ)) / 2) τ / ModularForm.eta τ ^ 3) := by
  rw [weierstrassSigma_periodPair_eq, jacobiTheta₂_shift_div_eta_pow_three,
    jacobiOddTheta_eq_eta_pow_three_mul]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp : -EisensteinSeries.G2 τ / (8 * π ^ 2) * (2 * π * Complex.I * z) ^ 2 =
      EisensteinSeries.G2 τ / 2 * z ^ 2 := by
    rw [show (2 * (π : ℂ) * Complex.I * z) ^ 2 = -(4 * (π : ℂ) ^ 2 * z ^ 2) by
      linear_combination 4 * (π : ℂ) ^ 2 * z ^ 2 * Complex.I_sq]
    field_simp [hpi]
    ring
  rw [hexp]
  set E : ℂ := cexp (EisensteinSeries.G2 τ / 2 * z ^ 2)
  set D : ℂ := ModularForm.eta (τ : ℂ) ^ 3
  set R : ℂ := (cexp (π * Complex.I * z) - cexp (-π * Complex.I * z)) *
    ∏' n : ℕ,
      ((1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) *
        (1 - cexp (-2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) /
          (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) ^ 2)
  have heta : D ≠ 0 := pow_ne_zero 3 (ModularForm.eta_ne_zero τ.2)
  rw [show Complex.I * D * (cexp (π * Complex.I * z) - cexp (-π * Complex.I * z)) * _ =
    Complex.I * D * R by rw [mul_assoc]]
  field_simp [heta, hpi, Complex.I_ne_zero]
  linear_combination -E * R * Complex.I_sq

/-- Infinite $q$-product formula for `PeriodPair.weierstrassSigma` on $\mathbb{Z}\tau +
\mathbb{Z}$:
$\sigma_{\Lambda_\tau}(z) = (2\pi i)^{-1} \exp\!\left(-\frac{G_2(\tau)}{8\pi^2}(2\pi i z)^2\right)
(e^{\pi i z} - e^{-\pi i z}) \prod_{n=1}^{\infty}
\frac{(1 - e^{2\pi i z} q^n)(1 - e^{-2\pi i z} q^n)}{(1 - q^n)^2}$. -/
theorem weierstrassSigma_periodPair_eq_tprod (τ : ℍ) (z : ℂ) :
    τ.periodPair.weierstrassSigma z =
      (2 * π * Complex.I)⁻¹ *
        cexp (-EisensteinSeries.G2 τ / (8 * π ^ 2) * (2 * π * Complex.I * z) ^ 2) *
        ((cexp (π * Complex.I * z) - cexp (-π * Complex.I * z)) *
          ∏' n : ℕ,
            ((1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) *
              (1 - cexp (-2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) /
                (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) ^ 2)) := by
  rw [weierstrassSigma_periodPair_eq_jacobiTheta₂, jacobiTheta₂_shift_div_eta_pow_three]

/-! ### 3. Exact Gaussian Lattice Evaluations at $\tau = i$ -/

/-- At the Gaussian point $\tau = i \in \mathbb{H}$, the holomorphic weight-$2$ Eisenstein series
evaluates to $G_2(i) = \pi$. -/
theorem G2_I : EisensteinSeries.G2 UpperHalfPlane.I = π := by
  have hSI : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_S_smul]
    change (-Complex.I)⁻¹ = Complex.I
    simp
  have hS := EisensteinSeries.G2_S_transform UpperHalfPlane.I
  rw [hSI, UpperHalfPlane.coe_I, Complex.I_sq,
    mul_div_cancel_right₀ (-2 * (π : ℂ)) Complex.I_ne_zero] at hS
  linear_combination hS / 2

/-- At the Gaussian point $\tau = i \in \mathbb{H}$, the normalized holomorphic weight-$2$
Eisenstein series evaluates to $E_2(i) = 3 / \pi$. -/
theorem E2_I : EisensteinSeries.E2 UpperHalfPlane.I = 3 / π := by
  simp only [EisensteinSeries.E2, Pi.smul_apply, smul_eq_mul, G2_I, riemannZeta_two]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Nonvanishing of the holomorphic weight-$2$ Eisenstein series at the Gaussian point:
$E_2(i) = 3 / \pi \neq 0$. -/
theorem E2_I_ne_zero : EisensteinSeries.E2 UpperHalfPlane.I ≠ 0 := by
  rw [E2_I]
  exact div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

end

end Papers.arxiv_2502_02432
