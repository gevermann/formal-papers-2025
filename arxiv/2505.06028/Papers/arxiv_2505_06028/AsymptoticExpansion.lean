module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emma Caizergues, François Durand, Marc Noy,
Élie de Panafieu, and Vlady Ravelomanana, "Probability of a Condorcet Winner for Large
Electorates: An Analytic Combinatorics Approach", arXiv:2505.06028 (v1),
https://arxiv.org/abs/2505.06028. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/


public import PaperLib.Combinatorics.Analytic.Multivariate.CumulantDaffodil
public import PaperLib.Combinatorics.Analytic.Multivariate.CumulantSmoothness
public import PaperLib.Combinatorics.Analytic.Multivariate.DaffodilUniqueness
public import PaperLib.Combinatorics.Analytic.Multivariate.Defs
public import PaperLib.Combinatorics.Analytic.Multivariate.GaussianIntegrals
public import PaperLib.Combinatorics.Analytic.Multivariate.LaplaceMethod
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2505_06028.AsymptoticCoeff
public import Papers.arxiv_2505_06028.AsymptoticContourBounds
public import Papers.arxiv_2505_06028.AsymptoticIntegrandApprox
public import Papers.arxiv_2505_06028.AsymptoticTaylor
public import Papers.arxiv_2505_06028.BoundarySaddle
public import Papers.arxiv_2505_06028.SingularityContour

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Full Asymptotic Expansion (`arXiv:2505.06028`, Appendix A.4)

Proves Theorem `\label{th:asympt_expansion}` (`arxiv.tex`, Appendix A.4, lines 3126–3453): the
all-orders $n^{-k/2}$ asymptotic expansion for boundary-saddle coefficient extraction under
$\bm{\kappa}_n = \bm{\lambda} n + O(1)$.

## Main declarations

- `asymptExpansion_normalized`: normalized all-orders $O(n^{-r/2})$ expansion.
- `asymptExpansion_asymptCoeff`: unnormalized `\eqref{eq:asympt_expansion}` with explicit
  `asymptCoeff`.
- `asymptExpansion_exists`: existential statement of `\label{th:asympt_expansion}` bundling
  boundedness, explicit $a_0$, and odd-$k$ vanishing when $\mathcal{C} = \emptyset$.
- `asymptExpansion_of_doesNotTendToInfOnBoundary`: literal boundary-non-attainment form.

## Source correspondence

- `arxiv.tex`:
  - Appendix A.4 (`\label{th:asympt_expansion}`, lines 3126–3453).

## Formalization notes

- Lines 3168–3171: corrected $a_0$ formula (see `AsymptoticCoeff`
  and `AsymptoticCoeffOne`).
-/

public section

namespace Papers.arxiv_2505_06028

open Asymptotics Filter MeasureTheory MvPowerSeries
open scoped Matrix Topology

private lemma integrableOn_finset_sum' {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (s : Set α) (t : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) : IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (by simp)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum' {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (s : Set α) (t : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    (∫ x in s, ∑ i ∈ t, f i x ∂μ) = ∑ i ∈ t, ∫ x in s, f i x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hft : ∀ i ∈ t, IntegrableOn (f i) s μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hat]
    rw [integral_add (hf a (by simp)) (integrableOn_finset_sum' s t hft), ih hft]

private lemma asymptExpansion_integrand_eq {d : ℕ}
    {B A : MvPowerSeries (Fin d) ℝ} {lam τ : Fin d → ℝ}
    (hζ_le : ∀ j : Fin d, Real.exp (τ j) ≤ 1)
    {n : ℕ} {y : ℝ} (_hy_pos : 0 < y) (hy_sq : (n : ℝ) * y ^ 2 = 1)
    (hZ_ne : (B.evalReal (Real.expVec τ) : ℂ) ≠ 0)
    (k : Fin d →₀ ℕ) (s : Fin d → ℝ)
    (hBz_ne : B.evalComplex (fun j ↦ (Real.expVec τ j : ℂ) *
      Complex.exp (Complex.I * (y : ℂ) * Complex.poleShift (criticalSet τ) s j)) ≠ 0)
    (hz_ne1 : ∀ j : Fin d, 1 - (Real.expVec τ j : ℂ) *
      Complex.exp (Complex.I * (y : ℂ) * Complex.poleShift (criticalSet τ) s j) ≠ 0) :
    let ζ := Real.expVec τ
    let S := subcriticalSet τ
    let C := criticalSet τ
    let Z := B.evalReal ζ
    let H := B.cumulantHessian τ
    let r_vec : Fin d → ℝ := fun j ↦ if j ∈ C then Real.exp (-y) else ζ j
    let dvec : Fin d → ℝ := fun j ↦ (k j : ℝ) - lam j * (n : ℝ)
    let t := Complex.poleShift C s
    let w : Fin d → ℂ := fun j ↦ Complex.I * (y : ℂ) * t j
    let z : Fin d → ℂ := fun j ↦ (ζ j : ℂ) * Complex.exp (w j)
    let E : ℂ := ((y : ℂ) ^ 2)⁻¹ * (Complex.log (B.evalComplex z / (Z : ℂ)) -
      ((∑ j : Fin d, (lam j : ℂ) * w j) +
        (1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d, (H j l : ℂ) * w j * w l))
    let ker := (Complex.I ^ C.card) *
      Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d, (H j l : ℂ) * t j * t l) /
      ∏ j ∈ C, ((s j : ℂ) + Complex.I)
    ((y : ℂ) ^ C.card) *
      (((A.evalComplex (Complex.torusPoint r_vec (y • s)) *
        (B.evalComplex (Complex.torusPoint r_vec (y • s)) / (Z : ℂ)) ^ n) /
        ∏ j : Fin d, (1 - Complex.torusPoint r_vec (y • s) j)) *
        ∏ j : Fin d, ((ζ j : ℂ) / Complex.torusPoint r_vec (y • s) j) ^ (k j)) =
      (A.evalComplex z * (∏ j ∈ S, (1 - z j)⁻¹) *
        (∏ j ∈ C, (w j / (Complex.exp (w j) - 1))) *
        Complex.exp (- ∑ j : Fin d, (dvec j : ℂ) * w j) * Complex.exp E) * ker := by
  intro ζ S C Z H r_vec dvec t w z E ker
  have htor_eq : Complex.torusPoint r_vec (y • s) = z := funext fun j ↦ by
    simpa [z, w, t, r_vec, ζ, C] using shrinking_torusPoint_eq_exp τ y s j
  have hpow := shrinking_pow_mul_prod_eq (B := B) (lam := lam) (τ := τ) (C := C) (H := H)
    hy_sq k (fun _ ↦ rfl) (fun _ ↦ rfl) hBz_ne hZ_ne
  have hny_inv : (n : ℂ) = ((y : ℂ) ^ 2)⁻¹ := by
    have hny2 : (n : ℂ) * (y : ℂ) ^ 2 = 1 := by exact_mod_cast hy_sq
    exact eq_inv_of_mul_eq_one_left hny2
  have hdisj : Disjoint S C := Finset.disjoint_left.mpr fun j hjS hjC ↦
    (mem_subcriticalSet_iff.mp hjS).ne (mem_criticalSet_iff.mp hjC)
  have hunion : S ∪ C = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j ↦ by
    rw [Finset.mem_union, mem_subcriticalSet_iff, mem_criticalSet_iff]
    exact lt_or_eq_of_le (hζ_le j)
  have hprod_split : (∏ j : Fin d, (1 - z j)) =
      (∏ j ∈ S, (1 - z j)) * (∏ j ∈ C, (1 - Complex.exp (w j))) := by
    rw [← hunion, Finset.prod_union hdisj]
    congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hζ1 : ζ j = 1 := by
      dsimp only [ζ]; rw [Real.expVec_apply]; exact mem_criticalSet_iff.mp hj
    simp [z, hζ1]
  have hC_factor : (y : ℂ) ^ C.card / (∏ j ∈ C, (1 - Complex.exp (w j))) =
      (∏ j ∈ C, (w j / (Complex.exp (w j) - 1))) *
        (Complex.I ^ C.card / ∏ j ∈ C, ((s j : ℂ) + Complex.I)) := by
    rw [← Finset.prod_const (b := (y : ℂ)) (s := C),
      ← Finset.prod_const (b := Complex.I) (s := C),
      ← Finset.prod_div_distrib, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have h1 : 1 - Complex.exp (w j) ≠ 0 := by
      have hτ0 : τ j = 0 := (Real.exp_eq_one_iff (τ j)).mp (mem_criticalSet_iff.mp hj)
      simpa [z, w, t, C, hτ0] using hz_ne1 j
    have h2 : Complex.exp (w j) - 1 ≠ 0 := fun h0 ↦ h1 (by linear_combination -h0)
    have h3 : (s j : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
      simpa using congr_arg Complex.im h0
    have hwj : w j = Complex.I * (y : ℂ) * ((s j : ℂ) + Complex.I) := by
      simp [w, t, Complex.poleShift_apply, hj]
    have h1' : 1 - Complex.exp (w j) = -(Complex.exp (w j) - 1) := by ring
    have h2' : Complex.exp (Complex.I * (y : ℂ) * ((s j : ℂ) + Complex.I)) - 1 ≠ 0 := by
      rwa [← hwj]
    rw [h1', hwj]
    field_simp [h2', h3]
    ring_nf; rw [Complex.I_sq]; ring
  rw [htor_eq,
    show ((A.evalComplex z * (B.evalComplex z / (Z : ℂ)) ^ n) /
        ∏ j : Fin d, (1 - z j)) * ∏ j : Fin d, ((ζ j : ℂ) / z j) ^ (k j) =
      A.evalComplex z * (1 / ∏ j : Fin d, (1 - z j)) *
        ((B.evalComplex z / (Z : ℂ)) ^ n *
          ∏ j : Fin d, ((ζ j : ℂ) / z j) ^ (k j)) by ring,
    hpow, hny_inv, sub_eq_add_neg, Complex.exp_add, Complex.exp_add, hprod_split]
  have hrearr : ∀ a b c d e : ℂ,
      a * (b * (1 / (c * d)) * e) = b * c⁻¹ * (a / d) * e :=
    fun a b c d e ↦ by rw [one_div, mul_inv, div_eq_mul_inv]; ring
  rw [hrearr, Finset.prod_inv_distrib, hC_factor]
  dsimp only [dvec, ker, E]
  set pA : ℂ := A.evalComplex z
  set pS : ℂ := ∏ j ∈ S, (1 - z j)⁻¹
  set pC : ℂ := ∏ j ∈ C, (w j / (Complex.exp (w j) - 1))
  set pD : ℂ := Complex.exp (- ∑ j : Fin d, ((k j : ℝ) - lam j * (n : ℝ) : ℂ) * w j)
  set pE : ℂ := Complex.exp (((y : ℂ) ^ 2)⁻¹ * (Complex.log (B.evalComplex z / (Z : ℂ)) -
    ((∑ j : Fin d, (lam j : ℂ) * w j) +
      (1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d, (H j l : ℂ) * w j * w l)))
  set pK : ℂ := Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d, (H j l : ℂ) * t j * t l)
  set pI : ℂ := Complex.I ^ C.card
  set pDen : ℂ := ∏ j ∈ C, ((s j : ℂ) + Complex.I)
  ring

private lemma asymptExpansion_box_pt_bound {d : ℕ}
    {B A : MvPowerSeries (Fin d) ℝ} {lam τ : Fin d → ℝ}
    (hζ_le : ∀ j : Fin d, Real.exp (τ j) ≤ 1)
    {r : ℕ} {D δ₀ δ₁ M_tay : ℝ}
    (htay_approx : ∀ {y : ℝ} {t : Fin d → ℂ} {dvec : Fin d → ℝ},
      0 < y → (∀ j ∈ criticalSet τ, t j ≠ 0) →
      y * (‖t‖ + 1) ≤ δ₀ → y * (‖t‖ + 1) ^ 3 ≤ δ₁ → ‖dvec‖ ≤ D →
      let ζ := Real.expVec τ
      let S := subcriticalSet τ
      let C := criticalSet τ
      let Z := B.evalReal ζ
      let H := B.cumulantHessian τ
      let w : Fin d → ℂ := fun j ↦ Complex.I * (y : ℂ) * t j
      let z : Fin d → ℂ := fun j ↦ (ζ j : ℂ) * Complex.exp (w j)
      let E : ℂ := ((y : ℂ) ^ 2)⁻¹ * (Complex.log (B.evalComplex z / (Z : ℂ)) -
        ((∑ j : Fin d, (lam j : ℂ) * w j) +
          (1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d, (H j l : ℂ) * w j * w l))
      B.evalComplex z ≠ 0 ∧ (∀ j : Fin d, 1 - z j ≠ 0) ∧
      ‖A.evalComplex z * (∏ j ∈ S, (1 - z j)⁻¹) *
          (∏ j ∈ C, (w j / (Complex.exp (w j) - 1))) *
          Complex.exp (- ∑ j : Fin d, (dvec j : ℂ) * w j) * Complex.exp E -
          ∑ k ∈ Finset.range r, (y : ℂ) ^ k * evalIPoly (asymptTaylorPoly B A τ k dvec) t‖ ≤
        M_tay * y ^ r * (‖t‖ + 1) ^ (3 * r))
    (hMtay_nn : 0 ≤ M_tay)
    {c_H K_H : ℝ} (_hcH_pos : 0 < c_H) (hKH_nn : 0 ≤ K_H)
    (hZ_ne : (B.evalReal (Real.expVec τ) : ℂ) ≠ 0)
    {n : ℕ} {y R : ℝ} (hy_pos : 0 < y) (hy_sq : (n : ℝ) * y ^ 2 = 1)
    (hyR0 : y * (R + 2) ≤ δ₀) (hyR1 : y * (R + 2) ^ 3 ≤ δ₁)
    (k : Fin d →₀ ℕ)
    (hdvec_bd : ‖(fun j : Fin d ↦ (k j : ℝ) - lam j * (n : ℝ))‖ ≤ D)
    {s : Fin d → ℝ} (hs_le : ‖s‖ ≤ R)
    (hker_bd : ‖(Complex.I ^ (criticalSet τ).card) *
      Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
        (B.cumulantHessian τ j l : ℂ) *
          Complex.poleShift (criticalSet τ) s j *
          Complex.poleShift (criticalSet τ) s l) /
      ∏ j ∈ criticalSet τ, ((s j : ℂ) + Complex.I)‖ ≤
      K_H * Real.exp (-(c_H / 2) * ‖s‖ ^ 2)) :
    let ζ := Real.expVec τ
    let C := criticalSet τ
    let H := B.cumulantHessian τ
    let r_vec : Fin d → ℝ := fun j ↦ if j ∈ C then Real.exp (-y) else ζ j
    let dvec : Fin d → ℝ := fun j ↦ (k j : ℝ) - lam j * (n : ℝ)
    let ker := (Complex.I ^ C.card) *
      Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
        (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l) /
      ∏ j ∈ C, ((s j : ℂ) + Complex.I)
    let G := ((y : ℂ) ^ C.card) *
      (((A.evalComplex (Complex.torusPoint r_vec (y • s)) *
        (B.evalComplex (Complex.torusPoint r_vec (y • s)) / (B.evalReal ζ : ℂ)) ^ n) /
        ∏ j : Fin d, (1 - Complex.torusPoint r_vec (y • s) j)) *
        ∏ j : Fin d, ((ζ j : ℂ) / Complex.torusPoint r_vec (y • s) j) ^ (k j))
    ‖G - ∑ j ∈ Finset.range r, (y : ℂ) ^ j *
        (evalIPoly (asymptTaylorPoly B A τ j dvec) (Complex.poleShift C s) * ker)‖ ≤
      M_tay * K_H * y ^ r * ((‖s‖ + 2) ^ (3 * r) * Real.exp (-(c_H / 2) * ‖s‖ ^ 2)) := by
  intro ζ C H r_vec dvec ker G
  let t : Fin d → ℂ := Complex.poleShift C s
  have ht_le : ‖t‖ + 1 ≤ R + 2 := by linarith [norm_poleShift_le_norm_add_one C s]
  have ht_ne : ∀ j ∈ C, t j ≠ 0 := fun j hj h0 ↦ by
    have him := congr_arg Complex.im h0
    simp [t, Complex.poleShift_apply, hj] at him
  have hyt0 : y * (‖t‖ + 1) ≤ δ₀ := (mul_le_mul_of_nonneg_left ht_le hy_pos.le).trans hyR0
  have hyt1 : y * (‖t‖ + 1) ^ 3 ≤ δ₁ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht_le 3) hy_pos.le).trans hyR1
  obtain ⟨hBz_ne, hz_ne1, hF_err⟩ := htay_approx hy_pos ht_ne hyt0 hyt1 hdvec_bd
  have hGs_eq := asymptExpansion_integrand_eq (A := A) (lam := lam) hζ_le hy_pos hy_sq hZ_ne k s
    (by simpa [t, C] using hBz_ne) (by simpa [t, C] using hz_ne1)
  have hsum_eq : (∑ j ∈ Finset.range r, (y : ℂ) ^ j *
        (evalIPoly (asymptTaylorPoly B A τ j dvec) t * ker)) =
      (∑ j ∈ Finset.range r, (y : ℂ) ^ j *
        evalIPoly (asymptTaylorPoly B A τ j dvec) t) * ker := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  change ‖G - ∑ j ∈ Finset.range r, (y : ℂ) ^ j *
      (evalIPoly (asymptTaylorPoly B A τ j dvec) t * ker)‖ ≤ _
  rw [show G = _ from hGs_eq, hsum_eq, ← sub_mul, norm_mul]
  have ht_le2 : ‖t‖ + 1 ≤ ‖s‖ + 2 := by linarith [norm_poleShift_le_norm_add_one C s]
  calc _ ≤ (M_tay * y ^ r * (‖t‖ + 1) ^ (3 * r)) *
        (K_H * Real.exp (-(c_H / 2) * ‖s‖ ^ 2)) :=
      mul_le_mul hF_err hker_bd (norm_nonneg _) (by positivity)
    _ ≤ (M_tay * y ^ r * (‖s‖ + 2) ^ (3 * r)) *
        (K_H * Real.exp (-(c_H / 2) * ‖s‖ ^ 2)) := by gcongr
    _ = M_tay * K_H * y ^ r * ((‖s‖ + 2) ^ (3 * r) * Real.exp (-(c_H / 2) * ‖s‖ ^ 2)) := by
      ring

private lemma norm_add_sub_le_three {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_sub_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)

private lemma asymptExpansion_normalized_zero
    {B A : MvPowerSeries (Fin 0) ℝ} [B.HasNonnegCoeffs] (hB : B ≠ 0)
    {lam τ : Fin 0 → ℝ} (hτ_mem : τ ∈ B.logConvDomain)
    {r : ℕ} (hr : 1 ≤ r) (κ : ℕ → Fin 0 →₀ ℕ) :
    let ζ := Real.expVec τ
    let S := MvPowerSeries.subcriticalSet τ
    (fun n : ℕ ↦
      MvPowerSeries.coeff (κ n) ((A * B ^ n).divProdOneSub) /
        ((B.evalReal ζ ^ n / ∏ j : Fin 0, ζ j ^ (κ n j)) *
          ((Real.sqrt (n : ℝ))⁻¹) ^ S.card) -
      ∑ k ∈ Finset.range r,
        asymptCoeff B A τ k (fun j ↦ (κ n j : ℝ) - lam j * (n : ℝ)) *
          ((Real.sqrt (n : ℝ))⁻¹) ^ k) =O[atTop]
    (fun n : ℕ ↦ ((Real.sqrt (n : ℝ))⁻¹) ^ r) := by
  intro ζ S
  have hS_emp : S = ∅ := Finset.eq_empty_of_forall_notMem fun j _ ↦ Fin.elim0 j
  have hC_emp : MvPowerSeries.criticalSet τ = ∅ :=
    Finset.eq_empty_of_forall_notMem fun j _ ↦ Fin.elim0 j
  have hH_pos : (B.cumulantHessian τ).PosDef :=
    ⟨by ext i; exact Fin.elim0 i, fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
  have hcoeff0 : ∀ n : ℕ, MvPowerSeries.coeff (κ n) ((A * B ^ n).divProdOneSub) =
      B.evalReal ζ ^ n * A.evalReal ζ := fun n ↦ by
    have heval0 : ∀ (F : MvPowerSeries (Fin 0) ℝ) (x : Fin 0 → ℝ),
        F.evalReal x = MvPowerSeries.coeff 0 F := fun F x ↦ by
      rw [evalReal_def, tsum_fintype, Finset.univ_unique]
      simp [Subsingleton.elim (default : Fin 0 →₀ ℕ) 0]
    have hmul0 : ∀ F G : MvPowerSeries (Fin 0) ℝ,
        MvPowerSeries.coeff 0 (F * G) = MvPowerSeries.coeff 0 F * MvPowerSeries.coeff 0 G :=
      fun F G ↦ by
        rw [MvPowerSeries.coeff_mul]
        exact Finset.sum_eq_single (0, 0)
          (fun p _ hp ↦ absurd (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) hp)
          (fun h0 ↦ absurd (Finset.mem_antidiagonal.mpr (zero_add 0)) h0)
    have hpow0 : ∀ k : ℕ, MvPowerSeries.coeff 0 (B ^ k) = MvPowerSeries.coeff 0 B ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, hmul0, ih, pow_succ]
    rw [Subsingleton.elim (κ n) 0, divProdOneSub_def, hmul0, coeff_geomProdSeries, mul_one,
      hmul0, hpow0 n, heval0 A ζ, heval0 B ζ]; ring
  have ha0 : ∀ dvec, asymptCoeff B A τ 0 dvec = A.evalReal ζ := fun dvec ↦ by
    rw [asymptCoeff_zero hH_pos, show MvPowerSeries.subcriticalSet τ = ∅ from hS_emp,
      Finset.prod_empty, div_one, pow_zero, one_mul, Matrix.det_fin_zero, Real.sqrt_one,
      div_one, mul_one]
    have : IsEmpty (MvPowerSeries.criticalSet τ) := ⟨fun x ↦ Fin.elim0 x.1⟩
    rw [gaussianOrthantIntegral_of_isEmpty, mul_one]
  have hak : ∀ k ≥ 1, ∀ dvec, asymptCoeff B A τ k dvec = 0 := fun k hk dvec ↦ by
    have hP0 : asymptTaylorPoly B A τ k dvec = 0 := by
      rw [asymptTaylorPoly_def]; dsimp only
      have hS1 : (PowerSeries.mk fun q ↦ expMomentPoly A ζ q) =
          PowerSeries.C (MvPolynomial.C (A.evalReal ζ)) := by
        refine PowerSeries.ext fun q ↦ ?_
        simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C]
        split_ifs with hq
        · subst hq; exact expMomentPoly_zero A ζ
        · rw [expMomentPoly_def]
          have : IsEmpty (Fin q → Fin 0) := ⟨fun f ↦ Fin.elim0 (f ⟨0, Nat.pos_of_ne_zero hq⟩)⟩
          simp
      have hS4 : (PowerSeries.mk fun q ↦ MvPolynomial.C (1 / (q.factorial : ℝ)) *
            (- ∑ j : Fin 0, MvPolynomial.C (dvec j) * MvPolynomial.X j) ^ q) = 1 := by
        refine PowerSeries.ext fun q ↦ ?_
        simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
        split_ifs with hq
        · subst hq; simp
        · simp [zero_pow hq]
      have hUB : (PowerSeries.mk fun q ↦ if q = 0 then (0 : MvPolynomial (Fin 0) ℝ)
            else MvPolynomial.C (1 / B.evalReal ζ) * expMomentPoly B ζ q) = 0 := by
        refine PowerSeries.ext fun q ↦ ?_
        simp only [PowerSeries.coeff_mk, map_zero]
        split_ifs with hq
        · rfl
        · rw [expMomentPoly_def]
          have : IsEmpty (Fin q → Fin 0) := ⟨fun f ↦ Fin.elim0 (f ⟨0, Nat.pos_of_ne_zero hq⟩)⟩
          simp
      have hEt : (PowerSeries.mk fun m ↦ if m = 0 then (0 : MvPolynomial (Fin 0) ℝ)
            else ∑ a ∈ Finset.Ico 1 (m + 2 + 1),
              MvPolynomial.C ((-1 : ℝ) ^ (a - 1) / (a : ℝ)) *
                PowerSeries.coeff (m + 2)
                  ((0 : PowerSeries (MvPolynomial (Fin 0) ℝ)) ^ a)) = 0 := by
        refine PowerSeries.ext fun m ↦ ?_
        simp only [PowerSeries.coeff_mk, map_zero]
        split_ifs with hm
        · rfl
        · refine Finset.sum_eq_zero fun a ha ↦ ?_
          have ha0 : a ≠ 0 := by have := (Finset.mem_Ico.mp ha).1; omega
          rw [zero_pow ha0, map_zero, mul_zero]
      have hS5 : (PowerSeries.mk fun m ↦ ∑ s ∈ Finset.range (m + 1),
            MvPolynomial.C (1 / (s.factorial : ℝ)) *
              PowerSeries.coeff m ((0 : PowerSeries (MvPolynomial (Fin 0) ℝ)) ^ s)) = 1 := by
        refine PowerSeries.ext fun m ↦ ?_
        simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
        split_ifs with hm
        · subst hm; simp
        · refine Finset.sum_eq_zero fun s _ ↦ ?_
          by_cases hs : s = 0
          · subst hs
            rw [pow_zero, PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
              mul_zero]
          · rw [zero_pow hs, map_zero, mul_zero]
      rw [show MvPowerSeries.subcriticalSet τ = ∅ from hS_emp,
        show MvPowerSeries.criticalSet τ = ∅ from hC_emp,
        Finset.prod_empty, Finset.prod_empty, hS1, hS4, hUB, hEt, hS5,
        mul_one, mul_one, mul_one, mul_one, PowerSeries.coeff_C,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    have hzero : ∀ s : Fin 0 → ℝ,
        evalIPoly (0 : MvPolynomial (Fin 0) ℝ)
          (Complex.poleShift (MvPowerSeries.criticalSet τ) s) = 0 := fun s ↦ by
      rw [evalIPoly_def, MvPolynomial.eval₂_zero]
    rw [asymptCoeff_def]; dsimp only; simp_rw [hP0, hzero]; simp
  have hZ_ne : B.evalReal ζ ≠ 0 :=
    (evalReal_expVec_pos_of_ne_zero hB (mem_logConvDomain_iff.mp hτ_mem).onClosedPolydisc).ne'
  refine IsBigO.of_bound 0 ?_
  refine (eventually_ge_atTop 1).mono fun n hn1 ↦ ?_
  simp only [zero_mul, norm_le_zero_iff]
  rw [hcoeff0 n, hS_emp, Finset.card_empty, pow_zero, mul_one, Fintype.prod_empty, div_one]
  have hsum_eq : (∑ k ∈ Finset.range r,
        asymptCoeff B A τ k (fun j ↦ (κ n j : ℝ) - lam j * (n : ℝ)) *
          ((Real.sqrt (n : ℝ))⁻¹) ^ k) = A.evalReal ζ := by
    rw [← Finset.sum_range_add_sum_Ico _ hr, Finset.range_one, Finset.sum_singleton, pow_zero,
      mul_one, ha0]
    have hrest : (∑ k ∈ Finset.Ico 1 r,
          asymptCoeff B A τ k (fun j ↦ (κ n j : ℝ) - lam j * (n : ℝ)) *
            ((Real.sqrt (n : ℝ))⁻¹) ^ k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hak k (Finset.mem_Ico.mp hk).1, zero_mul]
    rw [hrest, add_zero]
  rw [hsum_eq, mul_div_cancel_left₀ _ (pow_ne_zero n hZ_ne), sub_self]

/-! ### 5. Main Asymptotic Expansion Theorems -/

/-- Normalized all-orders asymptotic expansion (`\label{th:asympt_expansion}`, `arxiv.tex`
lines 3126–3177): dividing by $(B(\bm{\zeta})^n / \bm{\zeta}^{\bm{\kappa}_n}) n^{-|\mathcal{S}|/2}$
yields $\sum_{k=0}^{r-1} a_{k,n} n^{-k/2} + O(n^{-r/2})$. -/
theorem asymptExpansion_normalized {d : ℕ}
    {B A : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs] (hB : B ≠ 0)
    (hrank : B.HasFullRank) (haper : B.IsAperiodic)
    {lam τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain)
    (hτ_grad : B.cumulantGrad τ = lam)
    (hζ_le : ∀ j : Fin d, Real.exp (τ j) ≤ 1)
    (hA_conv : A.ConvergesNear (Real.expVec τ))
    {r : ℕ} (hr : 1 ≤ r)
    {κ : ℕ → Fin d →₀ ℕ}
    (hκ : ∀ j : Fin d,
      (fun n : ℕ ↦ (κ n j : ℝ) - lam j * (n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    let ζ := Real.expVec τ
    let S := MvPowerSeries.subcriticalSet τ
    (fun n : ℕ ↦
      MvPowerSeries.coeff (κ n) ((A * B ^ n).divProdOneSub) /
        ((B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j)) *
          ((Real.sqrt (n : ℝ))⁻¹) ^ S.card) -
      ∑ k ∈ Finset.range r,
        asymptCoeff B A τ k (fun j ↦ (κ n j : ℝ) - lam j * (n : ℝ)) *
          ((Real.sqrt (n : ℝ))⁻¹) ^ k) =O[atTop]
    (fun n : ℕ ↦ ((Real.sqrt (n : ℝ))⁻¹) ^ r) := by
  intro ζ S
  by_cases hd0 : d = 0
  · subst hd0; exact asymptExpansion_normalized_zero hB hτ_mem hr κ
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hζ_pos : ∀ j, 0 < ζ j := Real.expVec_pos τ
    have hζ_conv : B.OnClosedPolydisc ζ := (mem_logConvDomain_iff.mp hτ_mem).onClosedPolydisc
    have hA_closed : A.OnClosedPolydisc ζ := hA_conv.onClosedPolydisc
    have hZ_pos : 0 < B.evalReal ζ := evalReal_expVec_pos_of_ne_zero hB hζ_conv
    have hZ_ne : (B.evalReal ζ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ_pos.ne'
    set H := B.cumulantHessian τ
    set C := MvPowerSeries.criticalSet τ
    have hH_posDef : H.PosDef :=
      posDef_cumulantHessian_of_hasFullRank_of_mem_logConvDomain hB hrank hτ_mem
    obtain ⟨c_H, hcH_pos, hcH_bd⟩ := posDef_lower_bound hH_posDef
    obtain ⟨D, hD, N_κ, hκ_bd⟩ : ∃ D ≥ 0, ∃ N_κ : ℕ, ∀ n ≥ N_κ, ∀ j : Fin d,
        |(κ n j : ℝ) - lam j * (n : ℝ)| ≤ D := by
      have hbd := kappa_uniform_bound hd (δ := 0) (fun j ↦ by simpa using hκ j)
      obtain ⟨C_κ, hCκ_nn, hCκ_ev⟩ := hbd
      obtain ⟨N_κ, _, hNκ⟩ := hCκ_ev
      exact ⟨C_κ, hCκ_nn, N_κ, fun n hn j ↦ by simpa using hNκ n hn j⟩
    let dvec : ℕ → Fin d → ℝ := fun n j ↦ (κ n j : ℝ) - lam j * (n : ℝ)
    have hdvec_bd : ∀ n ≥ N_κ, ‖dvec n‖ ≤ D := fun n hn ↦
      (pi_norm_le_iff_of_nonneg hD).mpr fun j ↦ by
        simpa [Real.norm_eq_abs] using hκ_bd n hn j
    obtain ⟨δ₀, hδ₀_pos, δ₁, hδ₁_pos, M_tay, hMtay_nn, htay_approx⟩ :=
      exists_asymptTaylor_approx hd hB hτ_mem hτ_grad hζ_le hA_conv r hr hD
    obtain ⟨η, ⟨hη_pos, hη_lt⟩, c_g, hcg_pos, C_dom, hCdom_nn, N_dom, hNdom1, hdom⟩ :=
      local_gaussian_domination hd hrank hτ_mem hτ_grad hζ_le hA_closed hD hκ_bd
    obtain ⟨C_t, hCt_nn, N_t, hNt1, htail_bd⟩ :=
      tail_integral_isBigO hd hrank haper hτ_mem hζ_le hA_closed hD hκ_bd hη_pos hη_lt r
    let y_fn : ℕ → ℝ := fun n ↦ (Real.sqrt (n : ℝ))⁻¹
    let r_fn : ℕ → Fin d → ℝ := fun n j ↦ if j ∈ C then Real.exp (-y_fn n) else ζ j
    let T_cube : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi
    let Q_open : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (-η) η
    let R_fn : ℕ → ℝ := fun n ↦ (n : ℝ) ^ ((1 : ℝ) / 12)
    let B_box : ℕ → Set (Fin d → ℝ) := fun n ↦
      Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (-(R_fn n)) (R_fn n)
    let Q_s : ℕ → Set (Fin d → ℝ) := fun n ↦
      Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (-(η / y_fn n)) (η / y_fn n)
    let g_int : ℕ → (Fin d → ℝ) → ℂ := fun n θ ↦
      ((A.evalComplex (Complex.torusPoint (r_fn n) θ) *
        (B.evalComplex (Complex.torusPoint (r_fn n) θ) / (B.evalReal ζ : ℂ)) ^ n) /
        ∏ j : Fin d, (1 - Complex.torusPoint (r_fn n) θ j)) *
      ∏ j : Fin d, ((ζ j : ℂ) / Complex.torusPoint (r_fn n) θ j) ^ (κ n j)
    let G_s : ℕ → (Fin d → ℝ) → ℂ := fun n s ↦ ((y_fn n : ℂ) ^ C.card) * g_int n (y_fn n • s)
    let ker_s : (Fin d → ℝ) → ℂ := fun s ↦
      (Complex.I ^ C.card) *
        Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
          (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l) /
        ∏ j ∈ C, ((s j : ℂ) + Complex.I)
    let term_s : ℕ → ℕ → (Fin d → ℝ) → ℂ := fun n k s ↦
      evalIPoly (asymptTaylorPoly B A τ k (dvec n)) (Complex.poleShift C s) * ker_s s
    let ind : Fin d → ℝ := fun j ↦ if j ∈ C then 1 else 0
    let K_H : ℝ := Real.exp ((1 / 2 : ℝ) * dotProduct ind (H.mulVec ind))
    have hker_norm : ∀ s : Fin d → ℝ, ‖ker_s s‖ ≤ K_H * Real.exp (-(c_H / 2) * ‖s‖ ^ 2) :=
      fun s ↦ by
      dsimp only [ker_s]
      rw [norm_div, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_exp,
        quadForm_poleShift_re H C s, norm_prod]
      have hden_ge1 : (1 : ℝ) ≤ ∏ j ∈ C, ‖(s j : ℂ) + Complex.I‖ := by
        calc (1 : ℝ) = ∏ _j ∈ C, (1 : ℝ) := by simp
          _ ≤ ∏ j ∈ C, ‖(s j : ℂ) + Complex.I‖ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j _ ↦ by
              simpa using Complex.abs_im_le_norm ((s j : ℂ) + Complex.I)
      have hnorm_sq : ‖s‖ ^ 2 ≤ ∑ j : Fin d, s j ^ 2 := by
        have h1 : ‖s‖ ≤ Real.sqrt (∑ j : Fin d, s j ^ 2) :=
          (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j ↦ by
            rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt
              (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
        calc ‖s‖ ^ 2 ≤ (Real.sqrt (∑ j : Fin d, s j ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = ∑ j : Fin d, s j ^ 2 :=
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hexp : Real.exp ((1 / 2 : ℝ) * dotProduct ind (H.mulVec ind) -
            (1 / 2 : ℝ) * dotProduct s (H.mulVec s)) ≤ K_H * Real.exp (-(c_H / 2) * ‖s‖ ^ 2) := by
        rw [sub_eq_add_neg, Real.exp_add]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [hcH_bd s, hnorm_sq, hcH_pos]))
          (Real.exp_pos _).le
      exact (div_le_self (Real.exp_pos _).le hden_ge1).trans hexp
    have hL_all : ∀ k ∈ Finset.range r, ∃ Lk ≥ 0, ∀ v : Fin d → ℝ, ‖v‖ ≤ D →
        polyL1Norm (asymptTaylorPoly B A τ k v) ≤ Lk := fun k _ ↦ by
      obtain ⟨Lk, hLk0, hLk⟩ := asymptTaylorPoly_coeff_abs_sum_le B A τ k D
      exact ⟨Lk, hLk0, fun v hv ↦ by
        rw [polyL1Norm_def]
        exact hLk v fun j ↦ (norm_le_pi_norm v j).trans hv⟩
    choose L_k hLk_nn hLk_bd using hL_all
    let c_tail : ℝ := min (c_g / 2) (c_H / 4)
    have hctail_pos : 0 < c_tail := lt_min (by positivity) (by positivity)
    obtain ⟨K_sixth, hKsixth_nn, hsixth_bd⟩ := exp_neg_mul_rpow_sixth_le c_tail hctail_pos r
    let I_g : ℝ := ∫ s : Fin d → ℝ, Real.exp (-(c_g / 2) * ‖s‖ ^ 2)
    have hIg_int : Integrable (fun s : Fin d → ℝ ↦ Real.exp (-(c_g / 2) * ‖s‖ ^ 2)) :=
      integrable_exp_neg_mul_norm_sq hd (by positivity)
    let I_tay : ℝ := ∫ s : Fin d → ℝ, (‖s‖ + 2) ^ (3 * r) * Real.exp (-(c_H / 2) * ‖s‖ ^ 2)
    have hItay_int : Integrable (fun s : Fin d → ℝ ↦
        (‖s‖ + 2) ^ (3 * r) * Real.exp (-(c_H / 2) * ‖s‖ ^ 2)) :=
      integrable_norm_add_pow_mul_exp_neg_sq hd (by positivity) (3 * r)
    let I_k : ℕ → ℝ := fun k ↦
      ∫ s : Fin d → ℝ, (‖s‖ + 2) ^ (3 * k) * Real.exp (-(c_H / 4) * ‖s‖ ^ 2)
    have hIk_int : ∀ k : ℕ, Integrable (fun s : Fin d → ℝ ↦
        (‖s‖ + 2) ^ (3 * k) * Real.exp (-(c_H / 4) * ‖s‖ ^ 2)) := fun k ↦
      integrable_norm_add_pow_mul_exp_neg_sq hd (by positivity) (3 * k)
    let M_box : ℝ := M_tay * K_H * I_tay
    let M_ann : ℝ := C_dom * I_g * K_sixth
    let M_gtail : ℝ := ∑ k ∈ (Finset.range r).attach, L_k k.1 k.2 * K_H * I_k k.1 * K_sixth
    let M_tot : ℝ := C_t + (1 / (2 * Real.pi) ^ d) * (M_box + M_ann + M_gtail)
    -- Pick N₀ large enough that R_fn n < η / y_fn n, y_fn n * (R_fn n + 2) ≤ δ₀,
    -- y_fn n * (R_fn n + 2)^3 ≤ δ₁.
    have hN_box : ∃ N_b : ℕ, 1 ≤ N_b ∧ ∀ n ≥ N_b,
        R_fn n < η / y_fn n ∧
        y_fn n * (R_fn n + 2) ≤ δ₀ ∧
        y_fn n * (R_fn n + 2) ^ 3 ≤ δ₁ := by
      let δ_min : ℝ := min (min δ₀ δ₁) (min η 1)
      have hδm_pos : 0 < δ_min := lt_min (lt_min hδ₀_pos hδ₁_pos) (lt_min hη_pos zero_lt_one)
      let N_b : ℕ := max 1 (Nat.ceil ((27 / δ_min) ^ 4) + 1)
      refine ⟨N_b, le_max_left _ _, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      have hR_ge1 : 1 ≤ R_fn n := Real.one_le_rpow hn_ge1 (by norm_num)
      have hN_gt : (27 / δ_min) ^ 4 < (n : ℝ) := by
        have h1 : (27 / δ_min) ^ 4 ≤ (Nat.ceil ((27 / δ_min) ^ 4) : ℝ) := Nat.le_ceil _
        have h2 : Nat.ceil ((27 / δ_min) ^ 4) + 1 ≤ n := le_trans (le_max_right _ _) hn
        have h3 : (Nat.ceil ((27 / δ_min) ^ 4) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h2
        linarith
      have hq : 27 / δ_min < (n : ℝ) ^ ((1 : ℝ) / 4) := by
        have h1 := Real.rpow_lt_rpow (by positivity) hN_gt (show (0 : ℝ) < 1 / 4 by norm_num)
        rw [← Real.rpow_natCast (27 / δ_min) 4, ← Real.rpow_mul (by positivity)] at h1
        norm_num at h1
        exact h1
      have h27 : 27 * (n : ℝ) ^ (-(1 : ℝ) / 4) < δ_min := by
        rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg hn_pos.le,
          mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
        have := (div_lt_iff₀ hδm_pos).mp hq; linarith
      have hyR3 : y_fn n * (R_fn n + 2) ^ 3 ≤ 27 * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
        have h3 : (R_fn n + 2) ^ 3 ≤ (3 * R_fn n) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 3
        calc y_fn n * (R_fn n + 2) ^ 3 ≤ y_fn n * (3 * R_fn n) ^ 3 :=
              mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (Real.sqrt_nonneg _))
          _ = 27 * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
              dsimp only [y_fn, R_fn]
              rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le,
                ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 12)) 3, ← Real.rpow_mul hn_pos.le]
              rw [mul_left_comm, ← Real.rpow_add hn_pos]
              norm_num
      have hyR1 : y_fn n * (R_fn n + 2) ≤ y_fn n * (R_fn n + 2) ^ 3 := by
        have hsq : 1 ≤ (R_fn n + 2) ^ 2 := by nlinarith [hR_ge1]
        have h1 : R_fn n + 2 ≤ (R_fn n + 2) ^ 3 := by nlinarith [hR_ge1, hsq]
        exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.sqrt_nonneg _))
      have hy_pos : 0 < y_fn n := inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)
      have hδ0 : δ_min ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
      have hδ1 : δ_min ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
      have hδη : δ_min ≤ η := (min_le_right _ _).trans (min_le_left _ _)
      refine ⟨?_, hyR1.trans (hyR3.trans (h27.le.trans hδ0)), hyR3.trans (h27.le.trans hδ1)⟩
      rw [lt_div_iff₀ hy_pos]
      have : R_fn n * y_fn n ≤ y_fn n * (R_fn n + 2) := by nlinarith
      linarith
    obtain ⟨N_b, hNb1, hbox_props⟩ := hN_box
    let N₀ : ℕ := max (max N_κ N_dom) (max N_t N_b)
    refine IsBigO.of_bound M_tot ((eventually_ge_atTop N₀).mono fun n hn ↦ ?_)
    have hn_κ : N_κ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn_dom : N_dom ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_t : N_t ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_b : N_b ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hn1 : 1 ≤ n := le_trans hNb1 hn_b
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hy_pos : 0 < y_fn n := inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)
    have hy_le1 : y_fn n ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn1))
    have hy_sq : (n : ℝ) * (y_fn n) ^ 2 = 1 := by
      dsimp only [y_fn]; rw [inv_pow, Real.sq_sqrt hn_pos.le, mul_inv_cancel₀ hn_pos.ne']
    have hSC_card : S.card + C.card = d := by
      have hdisj : Disjoint S C := Finset.disjoint_left.mpr fun j hjS hjC ↦
        (mem_subcriticalSet_iff.mp hjS).ne (mem_criticalSet_iff.mp hjC)
      have hunion : S ∪ C = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j ↦ by
        rw [Finset.mem_union, mem_subcriticalSet_iff, mem_criticalSet_iff]
        exact lt_or_eq_of_le (hζ_le j)
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    obtain ⟨hR_lt, hyR0, hyR1⟩ := hbox_props n hn_b
    obtain ⟨hr_pos, hr_lt, _⟩ := shrinkingRadius_props hζ_le hy_pos
    obtain ⟨hF_r, hB_r, hA_r⟩ := shrinking_onClosedPolydisc_exp hζ_conv hA_closed hζ_le hy_pos n
    -- Express the normalized coefficient as the real part of the torus integral
    have hcoeff_c : ((MvPowerSeries.coeff (κ n) ((A * B ^ n).divProdOneSub) /
          ((B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j)) * (y_fn n) ^ S.card) : ℝ) : ℂ) =
        (1 / ((2 * Real.pi : ℂ) ^ d * (y_fn n : ℂ) ^ S.card)) * ∫ θ in T_cube, g_int n θ := by
      let pref_c : ℂ := (B.evalReal ζ : ℂ) ^ n / ∏ j : Fin d, (ζ j : ℂ) ^ (κ n j)
      have hint_eq : (∫ θ in T_cube, g_int n θ) = pref_c⁻¹ * ∫ θ in T_cube,
          ((A * B ^ n).divProdOneSub).evalComplex (Complex.torusPoint (r_fn n) θ) /
            ∏ j : Fin d, Complex.torusPoint (r_fn n) θ j ^ (κ n j) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun (isCompact_univ_pi fun _ ↦ isCompact_Icc).measurableSet
          fun θ _ ↦ shrinking_integrand_eq_pref_mul_exp hB_r hA_r hr_pos hr_lt n (κ n) θ
      rw [Complex.ofReal_div, coeff_eq_torus_integral_Icc hr_pos hF_r (κ n), hint_eq]
      have hcast : (((B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j)) * (y_fn n) ^ S.card : ℝ) : ℂ) =
          pref_c * (y_fn n : ℂ) ^ S.card := by dsimp [pref_c]; push_cast; rfl
      rw [hcast]; ring
    have hint_cube : IntegrableOn (g_int n) T_cube := by
      let pref_c : ℂ := (B.evalReal ζ : ℂ) ^ n / ∏ j : Fin d, (ζ j : ℂ) ^ (κ n j)
      rw [show g_int n = fun θ ↦ pref_c⁻¹ * (((A * B ^ n).divProdOneSub).evalComplex
          (Complex.torusPoint (r_fn n) θ) /
            ∏ j : Fin d, Complex.torusPoint (r_fn n) θ j ^ (κ n j)) from
        funext fun θ ↦ shrinking_integrand_eq_pref_mul_exp hB_r hA_r hr_pos hr_lt n (κ n) θ]
      exact (integrableOn_evalComplex_div_torusPoint_pow_Icc hr_pos hF_r (κ n)).const_mul pref_c⁻¹
    have hQ_sub : Q_open ⊆ T_cube := fun θ hθ j _ ↦
      ⟨by linarith [(hθ j (Set.mem_univ j)).1], (hθ j (Set.mem_univ j)).2.le.trans hη_lt.le⟩
    have hsplit_TQ : (∫ θ in T_cube, g_int n θ) =
        (∫ θ in Q_open, g_int n θ) + ∫ θ in T_cube \ Q_open, g_int n θ := by
      have h := setIntegral_union Set.disjoint_sdiff_right
        (((isCompact_univ_pi fun _ ↦ isCompact_Icc).diff
          (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)).measurableSet)
        (hint_cube.mono_set hQ_sub) (hint_cube.mono_set Set.sdiff_subset)
      rwa [Set.union_sdiff_cancel hQ_sub] at h
    -- Change of variables θ = y_fn n • s on Q_open
    have hcov : (1 / ((2 * Real.pi : ℂ) ^ d * (y_fn n : ℂ) ^ S.card)) *
          (∫ θ in Q_open, g_int n θ) =
        (1 / ((2 * Real.pi : ℂ) ^ d)) * ∫ s in Q_s n, G_s n s := by
      have hQs_meas : MeasurableSet (Q_s n) :=
        (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet
      have hsmul := integral_smul_eq (d := d) (y := y_fn n) hy_pos.ne' hQs_meas (g_int n)
      have himg : ((fun v : Fin d → ℝ ↦ y_fn n • v) '' Q_s n) = Q_open := by
        ext θ; constructor
        · rintro ⟨s, hs, rfl⟩ j _
          have h := hs j (Set.mem_univ j)
          simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Ioo] at h ⊢
          exact ⟨by have := mul_lt_mul_of_pos_left h.1 hy_pos
                    rwa [mul_neg, mul_div_cancel₀ _ hy_pos.ne'] at this,
            by have := mul_lt_mul_of_pos_left h.2 hy_pos
               rwa [mul_div_cancel₀ _ hy_pos.ne'] at this⟩
        · intro hθ
          refine ⟨(y_fn n)⁻¹ • θ, fun j _ ↦ ?_, by simp [smul_smul, hy_pos.ne']⟩
          have h := hθ j (Set.mem_univ j)
          simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Ioo] at h ⊢
          exact ⟨by calc -(η / y_fn n) = (y_fn n)⁻¹ * (-η) := by ring
              _ < (y_fn n)⁻¹ * θ j := mul_lt_mul_of_pos_left h.1 (inv_pos.mpr hy_pos),
            by rw [← inv_mul_eq_div]; exact mul_lt_mul_of_pos_left h.2 (inv_pos.mpr hy_pos)⟩
      rw [himg, abs_of_pos hy_pos] at hsmul
      have hG_pull : (∫ s in Q_s n, G_s n s) =
          (y_fn n : ℂ) ^ C.card * ∫ s in Q_s n, g_int n (y_fn n • s) := by
        dsimp only [G_s]; rw [integral_const_mul]
      rw [hG_pull, hsmul]
      have hyc_ne : (y_fn n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
      have hpow_d : (y_fn n : ℂ) ^ d = (y_fn n : ℂ) ^ S.card * (y_fn n : ℂ) ^ C.card := by
        rw [← pow_add, hSC_card]
      rw [Complex.ofReal_pow, hpow_d]
      field_simp [hyc_ne]
    have hB_sub_Qs : B_box n ⊆ Q_s n := fun s hs j _ ↦
      ⟨by linarith [(hs j (Set.mem_univ j)).1], (hs j (Set.mem_univ j)).2.trans hR_lt⟩
    have hGs_int_Qs : IntegrableOn (G_s n) (Q_s n) := by
      refine ((hIg_int.const_mul C_dom).integrableOn).mono' ?_ ?_
      · have hcont_g : Continuous (fun s : Fin d → ℝ ↦ G_s n s) := by
          dsimp only [G_s, g_int]
          have hsmul_cont : Continuous (fun s : Fin d → ℝ ↦ y_fn n • s) :=
            continuous_const_smul (y_fn n)
          have htor : Continuous (fun s : Fin d → ℝ ↦ Complex.torusPoint (r_fn n) (y_fn n • s)) :=
            (continuous_torusPoint (r_fn n)).comp hsmul_cont
          refine continuous_const.mul (Continuous.mul (Continuous.div (Continuous.mul
            ((continuous_evalComplex_torusPoint (fun j ↦ (hr_pos j).le) hA_r
              (fun j ↦ ⟨(hr_pos j).le, le_rfl⟩)).comp hsmul_cont)
            (((continuous_evalComplex_torusPoint (fun j ↦ (hr_pos j).le) hB_r
              (fun j ↦ ⟨(hr_pos j).le, le_rfl⟩)).comp hsmul_cont).div_const _ |>.pow n))
            (continuous_finsetProd _ fun j _ ↦
              continuous_const.sub ((continuous_apply j).comp htor))
            fun s ↦ Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ by
              have h1 : Complex.torusPoint (r_fn n) (y_fn n • s) j = 1 := sub_eq_zero.mp h0 |>.symm
              have h2 := congr_arg norm h1
              rw [Complex.norm_torusPoint_apply_of_nonneg (fun i ↦ (hr_pos i).le), norm_one] at h2
              exact (hr_lt j).ne h2)
            (continuous_finsetProd _ fun j _ ↦
              (continuous_const.div ((continuous_apply j).comp htor)
              fun s h0 ↦ by
                dsimp only [Function.comp_apply] at h0
                have h2 := congr_arg norm h0
                rw [Complex.norm_torusPoint_apply_of_nonneg (fun i ↦ (hr_pos i).le),
                  norm_zero] at h2
                exact (hr_pos j).ne' h2).pow _))
        exact hcont_g.aestronglyMeasurable
      · filter_upwards
          [ae_restrict_mem (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet]
          with s hs
        have hys : (y_fn n • s) ∈ Q_open := fun j _ ↦ by
          have h := hs j (Set.mem_univ j)
          simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Ioo] at h ⊢
          exact ⟨by have := mul_lt_mul_of_pos_left h.1 hy_pos
                    rwa [mul_neg, mul_div_cancel₀ _ hy_pos.ne'] at this,
            by have := mul_lt_mul_of_pos_left h.2 hy_pos
               rwa [mul_div_cancel₀ _ hy_pos.ne'] at this⟩
        calc ‖G_s n s‖ ≤ C_dom * Real.exp (-c_g * ‖s‖ ^ 2) := hdom n hn_dom s hys
          _ ≤ C_dom * Real.exp (-(c_g / 2) * ‖s‖ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖s‖, hcg_pos])) hCdom_nn
    have hsplit_Qs : (∫ s in Q_s n, G_s n s) =
        (∫ s in B_box n, G_s n s) + ∫ s in Q_s n \ B_box n, G_s n s := by
      have h := setIntegral_union Set.disjoint_sdiff_right
        (((isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet).diff
          (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet)
        (hGs_int_Qs.mono_set hB_sub_Qs) (hGs_int_Qs.mono_set Set.sdiff_subset)
      rwa [Set.union_sdiff_cancel hB_sub_Qs] at h
    -- Express the sum of asymptCoeff terms via integrals over B_box n and ℝ^d \ B_box n
    have hsum_terms : (∑ k ∈ Finset.range r,
          ((asymptCoeff B A τ k (dvec n) : ℝ) : ℂ) * (y_fn n : ℂ) ^ k) =
        (1 / ((2 * Real.pi : ℂ) ^ d)) *
          ((∫ s in B_box n, ∑ k ∈ Finset.range r, (y_fn n : ℂ) ^ k * term_s n k s) +
           ∑ k ∈ Finset.range r, (y_fn n : ℂ) ^ k * ∫ s in (B_box n)ᶜ, term_s n k s) := by
      have hterm_int : ∀ k ∈ Finset.range r, Integrable (term_s n k) := fun k _ ↦ by
        have h :=
          (integrable_evalIPoly_ker hH_posDef C (asymptTaylorPoly B A τ k (dvec n))).const_mul
          (Complex.I ^ C.card)
        refine h.congr (Eventually.of_forall fun s ↦ ?_)
        dsimp only [term_s, ker_s]; ring
      have hsplit_k : ∀ k ∈ Finset.range r,
          (∫ s : Fin d → ℝ, term_s n k s) =
            (∫ s in B_box n, term_s n k s) + ∫ s in (B_box n)ᶜ, term_s n k s := fun k hk ↦ by
        have h := setIntegral_union (disjoint_compl_right : Disjoint (B_box n) (B_box n)ᶜ)
          ((isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet.compl)
          (hterm_int k hk).integrableOn (hterm_int k hk).integrableOn
        rw [Set.union_compl_self, setIntegral_univ] at h
        exact h
      have hsum_box : (∫ s in B_box n, ∑ k ∈ Finset.range r, (y_fn n : ℂ) ^ k * term_s n k s) =
          ∑ k ∈ Finset.range r, (y_fn n : ℂ) ^ k * ∫ s in B_box n, term_s n k s := by
        rw [setIntegral_finset_sum' _ _ fun k hk ↦ ((hterm_int k hk).const_mul _).integrableOn]
        exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      rw [hsum_box, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← mul_add, ← hsplit_k k hk, asymptCoeff_complex_eq_integral]
      have hpull : (∫ s : Fin d → ℝ, term_s n k s) =
          Complex.I ^ C.card * ∫ s : Fin d → ℝ,
            evalIPoly (asymptTaylorPoly B A τ k (dvec n)) (Complex.poleShift C s) *
              Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ l : Fin d,
                (H j l : ℂ) * Complex.poleShift C s j * Complex.poleShift C s l) /
              ∏ j ∈ C, ((s j : ℂ) + Complex.I) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp only [term_s, ker_s]; ring)
      rw [hpull]; ring
    -- Bound each of the 4 error pieces:
    -- Piece 1: outer tail (from htail_bd)
    have hE1 : ‖(1 / ((2 * Real.pi : ℂ) ^ d * (y_fn n : ℂ) ^ S.card)) *
        ∫ θ in T_cube \ Q_open, g_int n θ‖ ≤ C_t * (y_fn n) ^ r := htail_bd n hn_t
    -- Piece 2: annulus Q_s n \ B_box n
    have hE2 : ‖∫ s in Q_s n \ B_box n, G_s n s‖ ≤ M_ann * (y_fn n) ^ r := by
      have hpt_ann : ∀ s ∈ Q_s n \ B_box n,
          ‖G_s n s‖ ≤ C_dom * Real.exp (-c_tail * (n : ℝ) ^ ((1 : ℝ) / 6)) *
            Real.exp (-(c_g / 2) * ‖s‖ ^ 2) := fun s hs ↦ by
        have hys : (y_fn n • s) ∈ Q_open := fun j _ ↦ by
          have h := hs.1 j (Set.mem_univ j)
          simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Ioo] at h ⊢
          exact ⟨by have := mul_lt_mul_of_pos_left h.1 hy_pos
                    rwa [mul_neg, mul_div_cancel₀ _ hy_pos.ne'] at this,
            by have := mul_lt_mul_of_pos_left h.2 hy_pos
               rwa [mul_div_cancel₀ _ hy_pos.ne'] at this⟩
        have hs_ge : R_fn n ≤ ‖s‖ := by
          by_contra hlt; push Not at hlt
          exact hs.2 fun j _ ↦ abs_lt.mp ((norm_le_pi_norm s j).trans_lt hlt)
        have hs_sq : (n : ℝ) ^ ((1 : ℝ) / 6) ≤ ‖s‖ ^ 2 := by
          have hR_sq : (R_fn n) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 6) := by
            dsimp only [R_fn]
            rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 12)) 2, ← Real.rpow_mul hn_pos.le]
            norm_num
          rw [← hR_sq]
          exact pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hs_ge 2
        calc ‖G_s n s‖ ≤ C_dom * Real.exp (-c_g * ‖s‖ ^ 2) := hdom n hn_dom s hys
          _ = C_dom * Real.exp (-(c_g / 2) * ‖s‖ ^ 2) * Real.exp (-(c_g / 2) * ‖s‖ ^ 2) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ C_dom * Real.exp (-c_tail * (n : ℝ) ^ ((1 : ℝ) / 6)) *
                Real.exp (-(c_g / 2) * ‖s‖ ^ 2) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCdom_nn) (Real.exp_pos _).le
              have hc : c_tail ≤ c_g / 2 := min_le_left _ _
              nlinarith [Real.rpow_nonneg hn_pos.le ((1 : ℝ) / 6)]
      calc ‖∫ s in Q_s n \ B_box n, G_s n s‖
          ≤ ∫ s in Q_s n \ B_box n, ‖G_s n s‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Q_s n \ B_box n, C_dom * Real.exp (-c_tail * (n : ℝ) ^ ((1 : ℝ) / 6)) *
              Real.exp (-(c_g / 2) * ‖s‖ ^ 2) :=
            setIntegral_mono_on (hGs_int_Qs.mono_set Set.sdiff_subset).norm
              ((hIg_int.const_mul _).integrableOn)
              (((isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet).diff
                (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet) hpt_ann
        _ ≤ ∫ s : Fin d → ℝ, C_dom * Real.exp (-c_tail * (n : ℝ) ^ ((1 : ℝ) / 6)) *
              Real.exp (-(c_g / 2) * ‖s‖ ^ 2) :=
            setIntegral_le_integral (hIg_int.const_mul _)
              (Eventually.of_forall fun _ ↦ by positivity)
        _ = C_dom * Real.exp (-c_tail * (n : ℝ) ^ ((1 : ℝ) / 6)) * I_g := integral_const_mul _ _
        _ ≤ C_dom * (K_sixth * (y_fn n) ^ r) * I_g := by gcongr; exact hsixth_bd n hn1
        _ = M_ann * (y_fn n) ^ r := by dsimp only [M_ann]; ring
    -- Piece 3: Gaussian tail on (B_box n)ᶜ for each k < r
    have hE3 : ‖∑ k ∈ Finset.range r, (y_fn n : ℂ) ^ k * ∫ s in (B_box n)ᶜ, term_s n k s‖ ≤
        M_gtail * (y_fn n) ^ r := by
      refine (norm_sum_le _ _).trans ?_
      rw [← Finset.sum_attach (Finset.range r)]
      dsimp only [M_gtail]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
      have hLk_k : 0 ≤ L_k k.1 k.2 := hLk_nn k.1 k.2
      have hyk : (y_fn n) ^ k.1 ≤ 1 := pow_le_one₀ hy_pos.le hy_le1
      have hpt_k : ∀ s ∈ (B_box n)ᶜ,
          ‖term_s n k.1 s‖ ≤ L_k k.1 k.2 * K_H * Real.exp (-c_tail * (n : ℝ) ^ ((1 : ℝ) / 6)) *
            ((‖s‖ + 2) ^ (3 * k.1) * Real.exp (-(c_H / 4) * ‖s‖ ^ 2)) := fun s hs ↦ by
        have hs_ge : R_fn n ≤ ‖s‖ := by
          by_contra hlt; push Not at hlt
          exact hs fun j _ ↦ abs_lt.mp ((norm_le_pi_norm s j).trans_lt hlt)
        have hs_sq : (n : ℝ) ^ ((1 : ℝ) / 6) ≤ ‖s‖ ^ 2 := by
          have hR_sq : (R_fn n) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 6) := by
            dsimp only [R_fn]
            rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 12)) 2, ← Real.rpow_mul hn_pos.le]
            norm_num
          rw [← hR_sq]
          exact pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hs_ge 2
        have hP_bd : ‖evalIPoly (asymptTaylorPoly B A τ k.1 (dvec n)) (Complex.poleShift C s)‖ ≤
            L_k k.1 k.2 * (‖s‖ + 2) ^ (3 * k.1) := by
          have h1 := norm_evalIPoly_le (asymptTaylorPoly_mem_support_deg_le B A τ k.1 (dvec n))
            (Complex.poleShift C s)
          have h2 : ‖Complex.poleShift C s‖ + 1 ≤ ‖s‖ + 2 := by
            linarith [norm_poleShift_le_norm_add_one C s]
          calc _ ≤ polyL1Norm (asymptTaylorPoly B A τ k.1 (dvec n)) * (‖s‖ + 2) ^ (3 * k.1) :=
                h1.trans (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) h2 _) (polyL1Norm_nonneg _))
            _ ≤ L_k k.1 k.2 * (‖s‖ + 2) ^ (3 * k.1) :=
                mul_le_mul_of_nonneg_right (hLk_bd k.1 k.2 (dvec n) (hdvec_bd n hn_κ))
                  (by positivity)
        dsimp only [term_s]; rw [norm_mul]
        calc _ ≤ (L_k k.1 k.2 * (‖s‖ + 2) ^ (3 * k.1)) *
              (K_H * Real.exp (-(c_H / 2) * ‖s‖ ^ 2)) :=
            mul_le_mul hP_bd (hker_norm s) (norm_nonneg _) (by positivity)
          _ = L_k k.1 k.2 * K_H * Real.exp (-(c_H / 4) * ‖s‖ ^ 2) *
                ((‖s‖ + 2) ^ (3 * k.1) * Real.exp (-(c_H / 4) * ‖s‖ ^ 2)) := by
              rw [show -(c_H / 2) * ‖s‖ ^ 2 = -(c_H / 4) * ‖s‖ ^ 2 + -(c_H / 4) * ‖s‖ ^ 2 by ring,
                Real.exp_add]; ring
          _ ≤ L_k k.1 k.2 * K_H * Real.exp (-c_tail * (n : ℝ) ^ ((1 : ℝ) / 6)) *
                ((‖s‖ + 2) ^ (3 * k.1) * Real.exp (-(c_H / 4) * ‖s‖ ^ 2)) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) (by positivity)
              have hc : c_tail ≤ c_H / 4 := min_le_right _ _
              nlinarith [Real.rpow_nonneg hn_pos.le ((1 : ℝ) / 6)]
      have hterm_int_k : Integrable (term_s n k.1) := by
        have h :=
          (integrable_evalIPoly_ker hH_posDef C (asymptTaylorPoly B A τ k.1 (dvec n))).const_mul
          (Complex.I ^ C.card)
        exact h.congr (Eventually.of_forall fun s ↦ by dsimp only [term_s, ker_s]; ring)
      have hint_k_bd : ‖∫ s in (B_box n)ᶜ, term_s n k.1 s‖ ≤
          L_k k.1 k.2 * K_H * I_k k.1 * K_sixth * (y_fn n) ^ r := by
        calc ‖∫ s in (B_box n)ᶜ, term_s n k.1 s‖
            ≤ ∫ s in (B_box n)ᶜ, ‖term_s n k.1 s‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ s in (B_box n)ᶜ, L_k k.1 k.2 * K_H * Real.exp (-c_tail * (n : ℝ) ^ ((1 : ℝ) / 6)) *
                ((‖s‖ + 2) ^ (3 * k.1) * Real.exp (-(c_H / 4) * ‖s‖ ^ 2)) :=
              setIntegral_mono_on hterm_int_k.norm.integrableOn
                ((hIk_int k.1).const_mul _).integrableOn
                (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet.compl hpt_k
          _ ≤ ∫ s : Fin d → ℝ, L_k k.1 k.2 * K_H * Real.exp (-c_tail * (n : ℝ) ^ ((1 : ℝ) / 6)) *
                ((‖s‖ + 2) ^ (3 * k.1) * Real.exp (-(c_H / 4) * ‖s‖ ^ 2)) :=
              setIntegral_le_integral ((hIk_int k.1).const_mul _)
                (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (mul_nonneg (by positivity)
                  (Real.exp_pos _).le))
          _ = L_k k.1 k.2 * K_H * Real.exp (-c_tail * (n : ℝ) ^ ((1 : ℝ) / 6)) * I_k k.1 :=
              integral_const_mul _ _
          _ ≤ L_k k.1 k.2 * K_H * (K_sixth * (y_fn n) ^ r) * I_k k.1 := by
              have hIk_nn : 0 ≤ I_k k.1 :=
                integral_nonneg fun _ ↦ mul_nonneg (by positivity) (Real.exp_pos _).le
              gcongr; exact hsixth_bd n hn1
          _ = L_k k.1 k.2 * K_H * I_k k.1 * K_sixth * (y_fn n) ^ r := by ring
      calc (y_fn n) ^ k.1 * ‖∫ s in (B_box n)ᶜ, term_s n k.1 s‖
          ≤ 1 * (L_k k.1 k.2 * K_H * I_k k.1 * K_sixth * (y_fn n) ^ r) :=
            mul_le_mul hyk hint_k_bd (norm_nonneg _) zero_le_one
        _ = L_k k.1 k.2 * K_H * I_k k.1 * K_sixth * (y_fn n) ^ r := one_mul _
    -- Piece 4: central box Taylor approximation error
    have hE4 : ‖(∫ s in B_box n, G_s n s) -
        ∫ s in B_box n, ∑ k ∈ Finset.range r, (y_fn n : ℂ) ^ k * term_s n k s‖ ≤
        M_box * (y_fn n) ^ r := by
      have hsum_int_B : IntegrableOn
          (fun s ↦ ∑ k ∈ Finset.range r, (y_fn n : ℂ) ^ k * term_s n k s) (B_box n) := by
        refine integrableOn_finset_sum' _ _ fun k _ ↦ ?_
        have h :=
          (integrable_evalIPoly_ker hH_posDef C (asymptTaylorPoly B A τ k (dvec n))).const_mul
          (Complex.I ^ C.card)
        have hk_int : Integrable (term_s n k) :=
          h.congr (Eventually.of_forall fun s ↦ by dsimp only [term_s, ker_s]; ring)
        exact (hk_int.const_mul _).integrableOn
      rw [← integral_sub (hGs_int_Qs.mono_set hB_sub_Qs) hsum_int_B]
      have hpt_B : ∀ s ∈ B_box n,
          ‖G_s n s - ∑ k ∈ Finset.range r, (y_fn n : ℂ) ^ k * term_s n k s‖ ≤
            M_tay * K_H * (y_fn n) ^ r * ((‖s‖ + 2) ^ (3 * r) *
              Real.exp (-(c_H / 2) * ‖s‖ ^ 2)) := fun s hs ↦ by
        have hs_le : ‖s‖ ≤ R_fn n := (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hn_pos.le _)).mpr
          fun j ↦ (abs_lt.mpr (hs j (Set.mem_univ j))).le
        exact asymptExpansion_box_pt_bound hζ_le htay_approx hMtay_nn hcH_pos (Real.exp_pos _).le
          hZ_ne hy_pos hy_sq hyR0 hyR1 (κ n) (hdvec_bd n hn_κ) hs_le (hker_norm s)
      calc ‖∫ s in B_box n, (G_s n s - ∑ k ∈ Finset.range r, (y_fn n : ℂ) ^ k * term_s n k s)‖
          ≤ ∫ s in B_box n, ‖G_s n s - ∑ k ∈ Finset.range r, (y_fn n : ℂ) ^ k * term_s n k s‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s in B_box n, M_tay * K_H * (y_fn n) ^ r *
              ((‖s‖ + 2) ^ (3 * r) * Real.exp (-(c_H / 2) * ‖s‖ ^ 2)) :=
            setIntegral_mono_on ((hGs_int_Qs.mono_set hB_sub_Qs).sub hsum_int_B).norm
              ((hItay_int.const_mul _).integrableOn)
              (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet hpt_B
        _ ≤ ∫ s : Fin d → ℝ, M_tay * K_H * (y_fn n) ^ r *
              ((‖s‖ + 2) ^ (3 * r) * Real.exp (-(c_H / 2) * ‖s‖ ^ 2)) :=
            setIntegral_le_integral (hItay_int.const_mul _)
              (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity)
                (mul_nonneg (by positivity) (Real.exp_pos _).le))
        _ = M_tay * K_H * (y_fn n) ^ r * I_tay := integral_const_mul _ _
        _ = M_box * (y_fn n) ^ r := by dsimp only [M_box]; ring
    -- Combine all 4 pieces via the triangle inequality
    have hdiff_c : (((MvPowerSeries.coeff (κ n) ((A * B ^ n).divProdOneSub) /
            ((B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j)) * (y_fn n) ^ S.card) -
          ∑ k ∈ Finset.range r, asymptCoeff B A τ k (dvec n) * (y_fn n) ^ k : ℝ) : ℂ)) =
        (1 / ((2 * Real.pi : ℂ) ^ d * (y_fn n : ℂ) ^ S.card)) * (∫ θ in T_cube \ Q_open,
          g_int n θ) +
        (1 / ((2 * Real.pi : ℂ) ^ d)) *
          (((∫ s in B_box n, G_s n s) -
            ∫ s in B_box n, ∑ k ∈ Finset.range r, (y_fn n : ℂ) ^ k * term_s n k s) +
           (∫ s in Q_s n \ B_box n, G_s n s) -
           ∑ k ∈ Finset.range r, (y_fn n : ℂ) ^ k * ∫ s in (B_box n)ᶜ, term_s n k s) := by
      rw [Complex.ofReal_sub, hcoeff_c, Complex.ofReal_sum]
      simp_rw [Complex.ofReal_mul, Complex.ofReal_pow]
      rw [hsum_terms, hsplit_TQ, mul_add, hcov, hsplit_Qs]
      set c1 : ℂ := 1 / ((2 * Real.pi : ℂ) ^ d * (y_fn n : ℂ) ^ S.card)
      set c2 : ℂ := 1 / ((2 * Real.pi : ℂ) ^ d)
      set i1 : ℂ := ∫ s in B_box n, G_s n s
      set i2 : ℂ := ∫ s in Q_s n \ B_box n, G_s n s
      set i3 : ℂ := ∫ θ in T_cube \ Q_open, g_int n θ
      set i4 : ℂ := ∫ s in B_box n, ∑ k ∈ Finset.range r, (y_fn n : ℂ) ^ k * term_s n k s
      set i5 : ℂ := ∑ k ∈ Finset.range r, (y_fn n : ℂ) ^ k * ∫ s in (B_box n)ᶜ, term_s n k s
      ring
    have hnorm_eq : ‖MvPowerSeries.coeff (κ n) ((A * B ^ n).divProdOneSub) /
          ((B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j)) * (y_fn n) ^ S.card) -
        ∑ k ∈ Finset.range r, asymptCoeff B A τ k (dvec n) * (y_fn n) ^ k‖ =
        ‖(((MvPowerSeries.coeff (κ n) ((A * B ^ n).divProdOneSub) /
            ((B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j)) * (y_fn n) ^ S.card) -
          ∑ k ∈ Finset.range r, asymptCoeff B A τ k (dvec n) * (y_fn n) ^ k : ℝ) : ℂ))‖ := by
      rw [Complex.norm_real]
    rw [hnorm_eq, hdiff_c, Real.norm_of_nonneg (pow_nonneg hy_pos.le r)]
    refine (norm_add_le _ _).trans ?_
    have hinner : ‖((∫ s in B_box n, G_s n s) -
          ∫ s in B_box n, ∑ k ∈ Finset.range r, (y_fn n : ℂ) ^ k * term_s n k s) +
          (∫ s in Q_s n \ B_box n, G_s n s) -
          ∑ k ∈ Finset.range r, (y_fn n : ℂ) ^ k * ∫ s in (B_box n)ᶜ, term_s n k s‖ ≤
        (M_box + M_ann + M_gtail) * (y_fn n) ^ r :=
      (norm_add_sub_le_three _ _ _).trans
        ((add_le_add (add_le_add hE4 hE2) hE3).trans_eq (by ring))
    have hE_rest : ‖(1 / ((2 * Real.pi : ℂ) ^ d)) *
          (((∫ s in B_box n, G_s n s) -
            ∫ s in B_box n, ∑ k ∈ Finset.range r, (y_fn n : ℂ) ^ k * term_s n k s) +
           (∫ s in Q_s n \ B_box n, G_s n s) -
           ∑ k ∈ Finset.range r, (y_fn n : ℂ) ^ k * ∫ s in (B_box n)ᶜ, term_s n k s)‖ ≤
        (1 / (2 * Real.pi) ^ d) * ((M_box + M_ann + M_gtail) * (y_fn n) ^ r) := by
      rw [norm_mul, norm_div, norm_one, norm_pow,
        show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
          rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]]
      exact mul_le_mul_of_nonneg_left hinner (by positivity)
    calc _ ≤ C_t * (y_fn n) ^ r + (1 / (2 * Real.pi) ^ d) * ((M_box + M_ann +
      M_gtail) * (y_fn n) ^ r) := add_le_add hE1 hE_rest
      _ = M_tot * (y_fn n) ^ r := by dsimp only [M_tot]; ring

/-- Unnormalized all-orders asymptotic expansion (`\label{th:asympt_expansion}`,
`\eqref{eq:asympt_expansion}`, `arxiv.tex` lines 3139–3153) with explicit coefficients
`asymptCoeff`. -/
theorem asymptExpansion_asymptCoeff {d : ℕ}
    {B A : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hrank : B.HasFullRank) (haper : B.IsAperiodic)
    {lam τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain)
    (hτ_grad : B.cumulantGrad τ = lam)
    (hζ_le : ∀ j : Fin d, Real.exp (τ j) ≤ 1)
    (hA_conv : A.ConvergesNear (Real.expVec τ))
    {r : ℕ} (hr : 1 ≤ r)
    {κ : ℕ → Fin d →₀ ℕ}
    (hκ : ∀ j : Fin d,
      (fun n : ℕ ↦ (κ n j : ℝ) - lam j * (n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    let ζ := Real.expVec τ
    let S := MvPowerSeries.subcriticalSet τ
    (fun n : ℕ ↦
      MvPowerSeries.coeff (κ n) ((A * B ^ n).divProdOneSub) -
        (B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j)) *
          (1 / (n : ℝ) ^ ((S.card : ℝ) / 2)) *
          ∑ k ∈ Finset.range r,
            asymptCoeff B A τ k (fun j ↦ (κ n j : ℝ) - lam j * (n : ℝ)) *
              (n : ℝ) ^ (-(k : ℝ) / 2)) =O[atTop]
    (fun n : ℕ ↦
      (B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j)) *
        (1 / (n : ℝ) ^ ((S.card : ℝ) / 2)) * (n : ℝ) ^ (-(r : ℝ) / 2)) := by
  intro ζ S
  by_cases hB0 : B = 0
  · subst hB0
    refine IsBigO.of_bound 0 ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
    have hn0 : n ≠ 0 := by omega
    rw [zero_pow hn0, mul_zero, divProdOneSub_def, zero_mul, map_zero, zero_mul,
      show (0 : MvPowerSeries (Fin d) ℝ).evalReal ζ = 0 by rw [evalReal_def]; simp,
      zero_pow hn0, zero_div, zero_mul, zero_mul, sub_self, norm_zero]
  have hnorm := asymptExpansion_normalized hB0 hrank haper hτ_mem hτ_grad hζ_le hA_conv hr hκ
  have hinv_rpow : ∀ (n : ℕ) (k : ℕ), 1 ≤ n →
      ((Real.sqrt (n : ℝ))⁻¹) ^ k = (n : ℝ) ^ (-(k : ℝ) / 2) := fun n k hn1 ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hn_pos.le]
    congr 1; ring
  have hscale : (fun n : ℕ ↦ (B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j)) *
        ((Real.sqrt (n : ℝ))⁻¹) ^ S.card) =O[atTop]
      (fun n : ℕ ↦ (B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j)) *
        (1 / (n : ℝ) ^ ((S.card : ℝ) / 2))) := by
    refine IsBigO.of_bound 1 ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [one_mul, hinv_rpow n S.card hn1, show -(S.card : ℝ) / 2 = -((S.card : ℝ) / 2) by ring,
      Real.rpow_neg hn_pos.le, one_div]
  have hmul := hscale.mul hnorm
  refine hmul.congr' ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
    ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
  · dsimp only
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hZ_ne : B.evalReal ζ ≠ 0 :=
      (evalReal_expVec_pos_of_ne_zero hB0
        (mem_logConvDomain_iff.mp hτ_mem).onClosedPolydisc).ne'
    have hpref_ne : (B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j)) *
        ((Real.sqrt (n : ℝ))⁻¹) ^ S.card ≠ 0 := by
      refine mul_ne_zero (div_ne_zero (pow_ne_zero n hZ_ne)
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (Real.expVec_pos τ j).ne'))
        (pow_ne_zero _ (inv_ne_zero (Real.sqrt_pos.mpr hn_pos).ne'))
    rw [mul_sub, mul_div_cancel₀ _ hpref_ne, hinv_rpow n S.card hn1,
      show -(S.card : ℝ) / 2 = -((S.card : ℝ) / 2) by ring, Real.rpow_neg hn_pos.le, ← one_div]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ by rw [hinv_rpow n k hn1]
  · dsimp only
    rw [hinv_rpow n r hn1]

/-- Existential statement of Theorem `\label{th:asympt_expansion}` (`arxiv.tex`, lines 3126–3177),
packaging the bounded coefficient functions $a_k(\bm{d})$, explicit $a_0$, odd-$k$ vanishing when
$\mathcal{C} = \emptyset$, and the all-orders expansion `\eqref{eq:asympt_expansion}`. -/
theorem asymptExpansion_exists {d : ℕ}
    {B A : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hrank : B.HasFullRank) (haper : B.IsAperiodic)
    {lam τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain)
    (hτ_grad : B.cumulantGrad τ = lam)
    (hζ_le : ∀ j : Fin d, Real.exp (τ j) ≤ 1)
    (hA_conv : A.ConvergesNear (Real.expVec τ))
    {r : ℕ} (hr : 1 ≤ r)
    {κ : ℕ → Fin d →₀ ℕ}
    (hκ : ∀ j : Fin d,
      (fun n : ℕ ↦ (κ n j : ℝ) - lam j * (n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    let ζ := Real.expVec τ
    let S := MvPowerSeries.subcriticalSet τ
    let H := B.cumulantHessian τ
    let M := MvPowerSeries.criticalInvSubmatrix H τ
    ∃ a : ℕ → (Fin d → ℝ) → ℝ,
      (∀ k : ℕ, ∃ C_k ≥ 0, ∀ᶠ n : ℕ in atTop,
        |a k (fun j ↦ (κ n j : ℝ) - lam j * (n : ℝ))| ≤ C_k) ∧
      (∀ dvec : Fin d → ℝ, a 0 dvec =
        (A.evalReal ζ / ∏ j ∈ S, (1 - ζ j)) *
        (1 / Real.sqrt ((2 * Real.pi) ^ d * H.det)) *
        MvPowerSeries.gaussianOrthantIntegral M) ∧
      (MvPowerSeries.criticalSet τ = ∅ → ∀ k : ℕ, Odd k → ∀ dvec : Fin d → ℝ, a k dvec = 0) ∧
      ((fun n : ℕ ↦
        MvPowerSeries.coeff (κ n) ((A * B ^ n).divProdOneSub) -
          (B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j)) *
            (1 / (n : ℝ) ^ ((S.card : ℝ) / 2)) *
            ∑ k ∈ Finset.range r,
              a k (fun j ↦ (κ n j : ℝ) - lam j * (n : ℝ)) *
                (n : ℝ) ^ (-(k : ℝ) / 2)) =O[atTop]
      (fun n : ℕ ↦
        (B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j)) *
          (1 / (n : ℝ) ^ ((S.card : ℝ) / 2)) * (n : ℝ) ^ (-(r : ℝ) / 2))) := by
  intro ζ S H M
  have hH_pos : H.PosDef := by
    by_cases hd0 : d = 0
    · subst hd0
      exact Matrix.posDef_iff_dotProduct_mulVec.mpr
        ⟨by ext i; exact Fin.elim0 i, fun x hx ↦ absurd (funext fun i ↦ Fin.elim0 i) hx⟩
    · exact posDef_cumulantHessian_of_hasFullRank_of_mem_logConvDomain
        (ne_zero_of_hasFullRank (Nat.pos_of_ne_zero hd0) hrank) hrank hτ_mem
  refine ⟨fun k dvec ↦ asymptCoeff B A τ k dvec, ?_, fun dvec ↦ asymptCoeff_zero hH_pos dvec,
    fun hC k hk dvec ↦ asymptCoeff_odd_eq_zero_of_criticalSet_empty B A τ hC hk dvec,
    asymptExpansion_asymptCoeff hrank haper hτ_mem hτ_grad hζ_le hA_conv hr hκ⟩
  intro k
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨|asymptCoeff B A τ k 0|, abs_nonneg _, Eventually.of_forall fun n ↦ ?_⟩
    rw [Subsingleton.elim (fun j : Fin 0 ↦ (κ n j : ℝ) - lam j * (n : ℝ)) 0]
  · obtain ⟨D, hD, N_κ, _, hκ_ev⟩ :=
      kappa_uniform_bound (Nat.pos_of_ne_zero hd0) (δ := 0) (fun j ↦ by simpa using hκ j)
    obtain ⟨C_k, hCk_nn, hCk_bd⟩ := asymptCoeff_bounded (B := B) (A := A) hH_pos k hD
    refine ⟨C_k, hCk_nn, (eventually_ge_atTop N_κ).mono fun n hn ↦
      hCk_bd _ <| (pi_norm_le_iff_of_nonneg hD).mpr
        fun j ↦ by simpa [Real.norm_eq_abs] using hκ_ev n hn j⟩

/-- Literal boundary-non-attainment form of Theorem `\label{th:asympt_expansion}` (`arxiv.tex`,
lines 3126–3177). -/
theorem asymptExpansion_of_doesNotTendToInfOnBoundary {d : ℕ}
    {B A : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hrank : B.HasFullRank) (haper : B.IsAperiodic) (hB_conv : B.ConvergesNear 0)
    (lam : Fin d → ℝ)
    (hbnd : DoesNotTendToInfOnBoundary B.logConvDomain
      (fun t ↦ B.cumulantGF t - ∑ j : Fin d, lam j * t j))
    (τ : Fin d → ℝ) (hτ_mem : τ ∈ B.logConvDomain)
    (hτ_min : ∀ t ∈ B.logConvDomain,
      B.cumulantGF τ - ∑ j : Fin d, lam j * τ j ≤ B.cumulantGF t - ∑ j : Fin d, lam j * t j)
    (hζ_le : ∀ j : Fin d, Real.exp (τ j) ≤ 1)
    (hA_conv : A.ConvergesNear (Real.expVec τ))
    {r : ℕ} (hr : 1 ≤ r)
    {κ : ℕ → Fin d →₀ ℕ}
    (hκ : ∀ j : Fin d,
      (fun n : ℕ ↦ (κ n j : ℝ) - lam j * (n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    let ζ := Real.expVec τ
    let S := MvPowerSeries.subcriticalSet τ
    (fun n : ℕ ↦
      MvPowerSeries.coeff (κ n) ((A * B ^ n).divProdOneSub) -
        (B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j)) *
          (1 / (n : ℝ) ^ ((S.card : ℝ) / 2)) *
          ∑ k ∈ Finset.range r,
            asymptCoeff B A τ k (fun j ↦ (κ n j : ℝ) - lam j * (n : ℝ)) *
              (n : ℝ) ^ (-(k : ℝ) / 2)) =O[atTop]
    (fun n : ℕ ↦
      (B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j)) *
        (1 / (n : ℝ) ^ ((S.card : ℝ) / 2)) * (n : ℝ) ^ (-(r : ℝ) / 2)) := by
  have hτ_grad : B.cumulantGrad τ = lam := by
    by_cases hd0 : d = 0
    · subst hd0; exact Subsingleton.elim _ _
    · have hB : B ≠ 0 := ne_zero_of_hasFullRank (Nat.pos_of_ne_zero hd0) hrank
      obtain ⟨τ₀, ⟨hτ₀_mem, -, hτ₀_grad⟩, -⟩ :=
        existsUnique_min_cumulantGF_sub_of_doesNotTendToInfOnBoundary hB hrank hB_conv lam hbnd
      have hτ_eq : τ = τ₀ := by
        by_contra hne
        linarith [cumulantGF_sub_lt_of_cumulantGrad_eq_of_mem_logConvDomain hrank
          hτ₀_mem hτ_mem hτ₀_grad hne, hτ_min τ₀ hτ₀_mem]
      simpa [hτ_eq] using hτ₀_grad
  exact asymptExpansion_asymptCoeff hrank haper hτ_mem hτ_grad hζ_le hA_conv hr hκ

end Papers.arxiv_2505_06028

end
