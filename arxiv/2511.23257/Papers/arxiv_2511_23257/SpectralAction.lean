module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Walter D. van Suijlekom,
   "Quadratic Forms, Real Zeros and Echoes of the Spectral Action", arXiv:2511.23257v1,
   https://arxiv.org/abs/2511.23257, DOI: https://doi.org/10.1007/s00220-025-05493-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
public import PaperLib.Analysis.OperatorIdeal.ArakiExpansional.TraceClass
public import Papers.arxiv_2511_23257.FiniteGeneral

import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spectral Action Expansions and Divided Differences

Formalization of Section 7 ("Spectral action and divided differences", lines 1396–1509) and the
spectral-action discussion in Section 4.3 (lines 1124–1146) of Alain Connes and Walter D. van
Suijlekom, *Quadratic Forms, Real Zeros and Echoes of the Spectral Action* (`arXiv:2511.23257v1`,
`Araki-final-oct25.tex`). Concrete non-vacuity witnesses live in
`Papers/arxiv_2511_23257/SpectralActionWitnesses.lean`.

## Main declarations

* **Section 7 boundedness & trace-class lemmas**: `arakiSpectralAction_bounded`,
  `arakiSpectralAction_traceClass`.
* **Hermite–Genocchi Fourier integral bridge**: `iteratedDeriv_of_isArakiAdmissible`,
  `hermiteGenocchi_eq_integral_fourier`.
* **Lemma 7.3 (general and finite-dimensional)**: `lem_sa_operatorTrace`, `iteratedTsum`,
  `lem_sa_zero`, `lem_sa_first`, `lem_sa_second`, `lem_sa`,
  `isResolventTraceClass_of_orthonormalBasis`, `lem_sa_finite_zero`, `lem_sa_finite`.
* **Proposition 7.5 and divided-difference symmetrization**:
  `hermiteGenocchi_two_symm`, `finVecℂ`, `finMatCLM`, `finDiagPMap`, `finPerturbCLM`,
  `sa_first_second_deriv_eq_sum_Q`, `prop_der_sa`.

## Source correspondence

Corresponds to `Araki-final-oct25.tex`:
* Section 7 (lines 1421–1441): `arakiSpectralAction_bounded`, `arakiSpectralAction_traceClass`.
* Section 7, Lemma 7.3 (lines 1455–1470): `lem_sa_operatorTrace`, `iteratedTsum`,
  `lem_sa_zero`, `lem_sa_first`, `lem_sa_second`, `lem_sa`, `lem_sa_finite_zero`,
  `lem_sa_finite`.
* Section 4.3 (lines 1124–1146) & Section 7, Proposition 7.5 (lines 1479–1509):
  `hermiteGenocchi_two_symm`, `sa_first_second_deriv_eq_sum_Q`, `prop_der_sa`.

## Formalization notes

1. In Lemma 7.3 (line 1459), the paper writes `f'[λ_{i_1}, ..., λ_{i_n}]` whereas
   line 1468 of the proof derives the exact order-`n` Hermite–Genocchi divided difference
   `f[λ_{i_1}, ..., λ_{i_n}, λ_{i_1}]` on `(n + 1)` nodes (witnessed in
   `Papers.arxiv_2511_23257.Errata.erratum3_poly_lem_sa_factorial` and
   `Errata.erratum3_gaussian_lem_sa_factorial`).
2. In Section 4.3 (line 1143), the second-derivative formula has a stray `1/2` factor omitted in
   Section 7 (line 1482) and Proposition 7.5 (lines 1495–1496); the `1/2`-free
   form is exact (witnessed in `Errata.erratum3_poly_spectral_action_half` and
   `Errata.erratum3_gaussian_spectral_action_half`).
-/

public section

noncomputable section

open Complex Finset Function Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal Real

namespace Papers.arxiv_2511_23257

/-! ### 1. Boundedness and trace-class regularity of Araki's spectral action -/

section SpectralActionRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Boundedness and norm-convergent Dyson expansion of `f(D + t R)` (Section 7,
lines 1421–1430): for `f` Fourier-admissible with constant `C ≥ 1` and `|t| * C * ‖R‖ < 1`,
`‖f(D + t R)‖ ≤ C / (1 - |t| * C * ‖R‖)` and the Taylor series converges in operator norm. -/
theorem arakiSpectralAction_bounded {f fHat : ℝ → ℂ} {C : ℝ}
    (hf : LinearPMap.IsArakiAdmissible f fHat C) (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) {t : ℝ} (ht : |t| * C * ‖R‖ < 1) :
    ‖D.arakiFuncCalc hD R fHat t‖ ≤ C / (1 - |t| * C * ‖R‖) ∧
      HasSum (fun n : ℕ ↦ t ^ n • D.arakiFuncCalcTerm hD R fHat n)
        (D.arakiFuncCalc hD R fHat t) :=
  ⟨LinearPMap.norm_arakiFuncCalc_le hf D hD R ht,
    LinearPMap.hasSum_arakiFuncCalcTerm hf D hD R ht⟩

/-- Trace-class regularity and real-analyticity of `tr f(D + t R)` (Section 7,
lines 1437–1441): for `s`-summable `D`, `f ∈ ℰ^s`, and `|t| * C * ‖R‖ < 1`, `f(D + t R)` is
trace-class and `t ↦ tr f(D + t R)` is real-analytic at `t`. -/
theorem arakiSpectralAction_traceClass {s : ℕ} {f fHat : ℝ → ℂ} {C : ℝ}
    (hf : LinearPMap.IsArakiSmoothClass s f fHat C) (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (hDs : D.IsResolventTraceClass s) (R : H →L[ℂ] H) {t : ℝ} (ht : |t| * C * ‖R‖ < 1) :
    D.arakiFuncCalc hD R fHat t ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule ∧
      AnalyticAt ℝ (fun τ : ℝ ↦ (D.arakiFuncCalc hD R fHat τ).operatorTrace) t :=
  ⟨LinearPMap.arakiFuncCalc_mem_traceClass hf D hD R
      ((LinearPMap.isResolventTraceClass_iff D s).mp hDs) ht,
    LinearPMap.analyticAt_operatorTrace_arakiFuncCalc hf D hD R
      ((LinearPMap.isResolventTraceClass_iff D s).mp hDs) ht⟩

end SpectralActionRegularity

/-! ### 2. Hermite–Genocchi Fourier integral bridge -/

section HermiteGenocchiBridge

private lemma hasDerivAt_fourier_moment {fHat : ℝ → ℂ}
    (h_int : ∀ k : ℕ, Integrable (fun ξ : ℝ ↦ ‖fHat ξ‖ * |ξ| ^ k))
    (hf_meas : AEStronglyMeasurable fHat volume) (n : ℕ) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ ∫ ξ : ℝ, fHat ξ * (I * (ξ : ℂ)) ^ n * Complex.exp (I * (ξ : ℂ) * (τ : ℂ)))
      (∫ ξ : ℝ, fHat ξ * (I * (ξ : ℂ)) ^ (n + 1) * Complex.exp (I * (ξ : ℂ) * (t : ℂ))) t := by
  let F : ℝ → ℝ → ℂ :=
    fun τ ξ ↦ fHat ξ * (I * (ξ : ℂ)) ^ n * Complex.exp (I * (ξ : ℂ) * (τ : ℂ))
  let F' : ℝ → ℝ → ℂ :=
    fun τ ξ ↦ fHat ξ * (I * (ξ : ℂ)) ^ (n + 1) * Complex.exp (I * (ξ : ℂ) * (τ : ℂ))
  let bound : ℝ → ℝ := fun ξ ↦ ‖fHat ξ‖ * |ξ| ^ (n + 1)
  have hF_meas : ∀ τ : ℝ, AEStronglyMeasurable (F τ) volume := fun τ ↦
    (hf_meas.mul (Continuous.aestronglyMeasurable (by fun_prop))).mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  have hF_int : Integrable (F t) volume := by
    refine Integrable.mono' (h_int n) (hF_meas t) (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs,
      show I * (ξ : ℂ) * (t : ℂ) = ((ξ * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hF'_meas : AEStronglyMeasurable (F' t) volume :=
    (hf_meas.mul (Continuous.aestronglyMeasurable (by fun_prop))).mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  have hbound : ∀ᵐ ξ ∂volume, ∀ τ ∈ Set.univ, ‖F' τ ξ‖ ≤ bound ξ := by
    filter_upwards with ξ τ _
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs,
      show I * (ξ : ℂ) * (τ : ℂ) = ((ξ * τ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hdiff : ∀ᵐ ξ ∂volume, ∀ τ ∈ Set.univ, HasDerivAt (F · ξ) (F' τ ξ) τ := by
    filter_upwards with ξ τ _
    dsimp only [F, F']
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (I * (ξ : ℂ) * (s : ℂ)))
        ((I * (ξ : ℂ)) * Complex.exp (I * (ξ : ℂ) * (τ : ℂ))) τ := by
      have hd := ((hasDerivAt_id τ).ofReal_comp.const_mul (I * (ξ : ℂ))).cexp
      exact hd.congr_deriv (by simp [mul_comm, mul_assoc])
    simpa [pow_succ, mul_assoc] using hexp.const_mul (fHat ξ * (I * (ξ : ℂ)) ^ n)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas hbound (h_int (n + 1)) hdiff).2

/-- Exact `n`-th derivative under the Fourier integral for any `IsArakiAdmissible` function:
`iteratedDeriv n f t = ∫ ξ, fHat ξ * (i ξ)^n * exp(i ξ t)`. -/
theorem iteratedDeriv_of_isArakiAdmissible {f fHat : ℝ → ℂ} {C : ℝ}
    (hf : LinearPMap.IsArakiAdmissible f fHat C) (n : ℕ) (t : ℝ) :
    iteratedDeriv n f t =
      ∫ ξ : ℝ, fHat ξ * (I * (ξ : ℂ)) ^ n * Complex.exp (I * (ξ : ℂ) * (t : ℂ)) := by
  induction n generalizing t with
  | zero =>
    rw [iteratedDeriv_zero, hf.fourier_eq t]
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by simp)
  | succ n ih =>
    have hfun : iteratedDeriv n f = fun τ : ℝ ↦
        ∫ ξ : ℝ, fHat ξ * (I * (ξ : ℂ)) ^ n * Complex.exp (I * (ξ : ℂ) * (τ : ℂ)) :=
      funext ih
    rw [iteratedDeriv_succ, hfun]
    exact (hasDerivAt_fourier_moment hf.integrable_moment hf.aestronglyMeasurable n t).deriv

/-- **Hermite–Genocchi Fourier integral bridge**: for any `IsArakiAdmissible f fHat C` and any
node tuple `x : Fin (n + 1) → ℝ`,
`∫ ξ, fHat ξ * (i ξ)^n * ∫ u in fullSimplex n, exp(i ξ β_x(u)) = hermiteGenocchi n f x`. -/
theorem hermiteGenocchi_eq_integral_fourier {f fHat : ℝ → ℂ} {C : ℝ}
    (hf : LinearPMap.IsArakiAdmissible f fHat C) (n : ℕ) (x : Fin (n + 1) → ℝ) :
    ∫ ξ : ℝ, fHat ξ * (I * (ξ : ℂ)) ^ n *
        (∫ u in TauCeti.fullSimplex n,
          Complex.exp (I * (ξ : ℂ) * ((Lagrange.simplexBarycenter (E := ℝ) x u : ℝ) : ℂ))) =
      Lagrange.hermiteGenocchi n f x := by
  let μS := volume.restrict (TauCeti.fullSimplex n)
  let Φ : EuclideanSpace ℝ (Fin n) × ℝ → ℂ := fun p ↦
    fHat p.2 * (I * (p.2 : ℂ)) ^ n *
      Complex.exp (I * (p.2 : ℂ) * ((Lagrange.simplexBarycenter (E := ℝ) x p.1 : ℝ) : ℂ))
  have hΦ_meas : AEStronglyMeasurable Φ (μS.prod volume) := by
    have hb : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦
        Lagrange.simplexBarycenter (E := ℝ) x u) :=
      Lagrange.continuous_simplexBarycenter x
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (I * (p.2 : ℂ)) ^ n * Complex.exp (I * (p.2 : ℂ) *
          ((Lagrange.simplexBarycenter (E := ℝ) x p.1 : ℝ) : ℂ))) := by
      fun_prop
    exact (hf.aestronglyMeasurable.comp_snd.mul hcont.aestronglyMeasurable).congr
      (Eventually.of_forall fun p ↦ by simp only [Φ, Pi.mul_apply, mul_assoc])
  have hmaj : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      (1 : ℝ) * (‖fHat p.2‖ * |p.2| ^ n)) (μS.prod volume) :=
    Integrable.mul_prod
      (integrableOn_const (TauCeti.isCompact_fullSimplex n).measure_ne_top)
      (hf.integrable_moment n)
  have hΦ_int : Integrable Φ (μS.prod volume) := by
    refine Integrable.mono' hmaj hΦ_meas (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Φ]
    rw [one_mul, norm_mul, norm_mul, norm_pow, norm_mul, norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs,
      show I * (p.2 : ℂ) * ((Lagrange.simplexBarycenter (E := ℝ) x p.1 : ℝ) : ℂ) =
        ((p.2 * Lagrange.simplexBarycenter (E := ℝ) x p.1 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hswap := integral_integral_swap (f := fun u ξ ↦ Φ (u, ξ)) hΦ_int
  rw [Lagrange.hermiteGenocchi_apply, Lagrange.simplexAverage_apply]
  have hleft : (∫ ξ : ℝ, fHat ξ * (I * (ξ : ℂ)) ^ n *
        (∫ u in TauCeti.fullSimplex n,
          Complex.exp (I * (ξ : ℂ) *
            ((Lagrange.simplexBarycenter (E := ℝ) x u : ℝ) : ℂ)))) =
      ∫ ξ : ℝ, ∫ u : EuclideanSpace ℝ (Fin n), Φ (u, ξ) ∂μS := by
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [Φ]
    rw [← integral_const_mul]
  rw [hleft, ← hswap]
  refine setIntegral_congr_fun (TauCeti.isClosed_fullSimplex n).measurableSet fun u _ ↦ ?_
  exact (iteratedDeriv_of_isArakiAdmissible hf n
    (Lagrange.simplexBarycenter (E := ℝ) x u)).symm

private lemma expUnitary_inner_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) {e : H} (he : e ∈ D.domain)
    {lam : ℝ} (hDe : D ⟨e, he⟩ = (lam : ℂ) • e) (t : ℝ) (x : H) :
    ⟪e, D.expUnitary hD t x⟫_ℂ = Complex.exp (I * (t : ℂ) * (lam : ℂ)) * ⟪e, x⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, LinearPMap.adjoint_expUnitary,
    LinearPMap.expUnitary_apply_of_apply_eq_smul hD he hDe (-t), inner_smul_left]
  congr 1
  rw [← Complex.exp_conj]
  congr 1
  simp [mul_assoc]

end HermiteGenocchiBridge

/-! ### 3. Lemma 7.3: derivatives of `tr f(D + t R)` -/

section LemmaSA

private lemma hasSum_dysonChain_order_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) {e : H} (he : e ∈ D.domain) {lam : ℝ} (hDe : D ⟨e, he⟩ = (lam : ℂ) • e)
    (ξ : ℝ) (s : Fin 2 → ℝ) (hs : s 0 + s 1 = 1) :
    ⟪e, D.dysonChain hD R ξ s e⟫_ℂ =
      ⟪e, R e⟫_ℂ * Complex.exp (I * (ξ : ℂ) * (lam : ℂ)) := by
  rw [LinearPMap.dysonChain_succ, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, LinearPMap.dysonChain_zero,
    show Fin.tail s 0 = s 1 from rfl,
    LinearPMap.expUnitary_apply_of_apply_eq_smul hD he hDe (s 1 * ξ),
    ContinuousLinearMap.map_smul, expUnitary_inner_left hD he hDe (s 0 * ξ),
    inner_smul_right, mul_left_comm, ← mul_assoc, ← Complex.exp_add, mul_comm (Complex.exp _)]
  congr 1
  rw [show I * ((s 1 * ξ : ℝ) : ℂ) * (lam : ℂ) + I * ((s 0 * ξ : ℝ) : ℂ) * (lam : ℂ) =
      I * (ξ : ℂ) * (lam : ℂ) * ((s 0 + s 1 : ℝ) : ℂ) by push_cast; ring,
    hs, Complex.ofReal_one, mul_one]

/-- Exact Taylor trace-derivative identity at `t = 0` (Section 7, Lemma 7.3):
`t ↦ tr f(D + t R)` is smooth at `0` with `n`-th derivative `n! * tr(arakiFuncCalcTerm ... n)`. -/
theorem lem_sa_operatorTrace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {s : ℕ} {f fHat : ℝ → ℂ} {C : ℝ}
    (hf : LinearPMap.IsArakiSmoothClass s f fHat C) (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (hDs : D.IsResolventTraceClass s) (R : H →L[ℂ] H) (n : ℕ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (D.arakiFuncCalc hD R fHat t).operatorTrace) 0 ∧
      iteratedDeriv n (fun t : ℝ ↦ (D.arakiFuncCalc hD R fHat t).operatorTrace) 0 =
        (n.factorial : ℂ) * (D.arakiFuncCalcTerm hD R fHat n).operatorTrace :=
  ⟨LinearPMap.contDiffAt_operatorTrace_arakiFuncCalc hf D hD R
      ((LinearPMap.isResolventTraceClass_iff D s).mp hDs) (by simp),
    LinearPMap.iteratedDeriv_operatorTrace_arakiFuncCalc_zero hf D hD R
      ((LinearPMap.isResolventTraceClass_iff D s).mp hDs) n⟩

/-- Zeroth-order trace formula (Section 7, Lemma 7.3 at `n = 0`) on general (possibly
infinite-dimensional) Hilbert spaces. -/
theorem lem_sa_zero {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {s : ℕ} {f fHat : ℝ → ℂ} {C : ℝ} (hf : LinearPMap.IsArakiSmoothClass s f fHat C)
    (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (hDs : D.IsResolventTraceClass s)
    (R : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (hb_dom : ∀ i, b i ∈ D.domain) (hb_eig : ∀ i, D ⟨b i, hb_dom i⟩ = (lam i : ℂ) • b i) :
    (D.arakiFuncCalc hD R fHat 0).operatorTrace = ∑' i : ι, f (lam i) := by
  have htr_mem := LinearPMap.arakiFuncCalc_mem_traceClass hf D hD R
    ((LinearPMap.isResolventTraceClass_iff D s).mp hDs) (t := 0) (by simp)
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htr_mem b]
  refine tsum_congr fun i ↦ ?_
  rw [LinearPMap.arakiFuncCalc_zero_apply_of_apply_eq_smul hf.isArakiAdmissible D hD R
    (hb_dom i) (hb_eig i), inner_smul_right,
    inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
  simp

/-- First-order spectral action derivative (Section 7, Lemma 7.3 at `n = 1` on general, possibly
infinite-dimensional Hilbert spaces):
`d/dt tr f(D + t R)|_{t=0} = ∑' i, ⟪b i, R (b i)⟫_ℂ * deriv f (lam i)`. -/
theorem lem_sa_first {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {s : ℕ} {f fHat : ℝ → ℂ} {C : ℝ}
    (hf : LinearPMap.IsArakiSmoothClass s f fHat C) (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (hDs : D.IsResolventTraceClass s) (R : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (hb_dom : ∀ i, b i ∈ D.domain) (hb_eig : ∀ i, D ⟨b i, hb_dom i⟩ = (lam i : ℂ) • b i) :
    deriv (fun t : ℝ ↦ (D.arakiFuncCalc hD R fHat t).operatorTrace) 0 =
      ∑' i : ι, ⟪b i, R (b i)⟫_ℂ * deriv f (lam i) := by
  have h1 := (lem_sa_operatorTrace hf D hD hDs R 1).2
  rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul] at h1
  rw [h1]
  have htc : D.arakiFuncCalcTerm hD R fHat 1 ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    LinearPMap.arakiFuncCalcTerm_mem_traceClass hf D hD R
      ((LinearPMap.isResolventTraceClass_iff D s).mp hDs) 1
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htc b]
  refine tsum_congr fun i ↦ ?_
  have hf_adm := hf.isArakiAdmissible
  rw [LinearPMap.arakiFuncCalcTerm_apply hf_adm D hD R 1 (b i)]
  have hint_ξ : Integrable (fun ξ : ℝ ↦ fHat ξ • D.arakiExpansionalTerm hD R ξ 1 (b i)) := by
    refine Integrable.mono' ((hf_adm.integrable_moment 1).const_mul (‖R‖ * ‖b i‖))
      (hf_adm.aestronglyMeasurable.smul
        (LinearPMap.continuous_arakiExpansionalTerm_apply D hD R 1
          (b i)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_smul]
    calc ‖fHat ξ‖ * ‖D.arakiExpansionalTerm hD R ξ 1 (b i)‖
        ≤ ‖fHat ξ‖ * (((|ξ| * ‖R‖) ^ 1 / ((1 : ℕ).factorial : ℝ)) * ‖b i‖) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
            (LinearPMap.norm_arakiExpansionalTerm_le D hD R ξ 1) (norm_nonneg _))
      _ = ‖R‖ * ‖b i‖ * (‖fHat ξ‖ * |ξ| ^ 1) := by simp; ring
  have hpull_ξ : ⟪b i, ∫ ξ : ℝ, fHat ξ • D.arakiExpansionalTerm hD R ξ 1 (b i)⟫_ℂ =
      ∫ ξ : ℝ, ⟪b i, fHat ξ • D.arakiExpansionalTerm hD R ξ 1 (b i)⟫_ℂ := by
    change (innerSL ℂ (b i)) _ = _
    rw [← (innerSL ℂ (b i)).integral_comp_comm hint_ξ]
    rfl
  rw [hpull_ξ]
  have hterm_inner : ∀ ξ : ℝ,
      ⟪b i, fHat ξ • D.arakiExpansionalTerm hD R ξ 1 (b i)⟫_ℂ =
        ⟪b i, R (b i)⟫_ℂ *
          (fHat ξ * (I * (ξ : ℂ)) ^ 1 * Complex.exp (I * (ξ : ℂ) * (lam i : ℂ))) :=
    fun ξ ↦ by
      simp only [inner_smul_right, LinearPMap.arakiExpansionalTerm_apply]
      have hcont_u : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦
          D.dysonChain hD R ξ (LinearPMap.simplexWeights u) (b i)) :=
        (LinearPMap.continuous_dysonChain_apply D hD R (b i)).comp
          ((LinearPMap.continuous_simplexWeights 1).prodMk continuous_const)
      have hint_u : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦
          D.dysonChain hD R ξ (LinearPMap.simplexWeights u) (b i))
          (volume.restrict (TauCeti.fullSimplex 1)) :=
        hcont_u.continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex 1)
      have hpull : ⟪b i, ∫ u in TauCeti.fullSimplex 1,
            D.dysonChain hD R ξ (LinearPMap.simplexWeights u) (b i)⟫_ℂ =
          ∫ u in TauCeti.fullSimplex 1,
            ⟪b i, D.dysonChain hD R ξ (LinearPMap.simplexWeights u) (b i)⟫_ℂ := by
        change (innerSL ℂ (b i)) _ = _
        rw [← (innerSL ℂ (b i)).integral_comp_comm hint_u]
        rfl
      rw [hpull]
      have hconst_u : ∀ u : EuclideanSpace ℝ (Fin 1),
          ⟪b i, D.dysonChain hD R ξ (LinearPMap.simplexWeights u) (b i)⟫_ℂ =
            ⟪b i, R (b i)⟫_ℂ * Complex.exp (I * (ξ : ℂ) * (lam i : ℂ)) := fun u ↦
        hasSum_dysonChain_order_one hD R (hb_dom i) (hb_eig i) ξ (LinearPMap.simplexWeights u)
          (by simpa [Fin.sum_univ_two] using LinearPMap.sum_simplexWeights u)
      simp_rw [hconst_u]
      rw [setIntegral_const, TauCeti.volume_real_fullSimplex 1, Nat.factorial_one,
        Nat.cast_one, inv_one, one_smul]
      ring
  simp_rw [hterm_inner]
  rw [integral_const_mul, ← iteratedDeriv_of_isArakiAdmissible hf_adm 1 (lam i),
    iteratedDeriv_one]

/-- Second-order spectral action derivative (Section 7, Lemma 7.3 at `n = 2` on general, possibly
infinite-dimensional Hilbert spaces):
`d²/dt² tr f(D + t R)|_{t=0}` equals
`2 * ∑' i, ∑' j, ⟪b i, R (b j)⟫ * ⟪b j, R (b i)⟫ * f[λ_i, λ_j, λ_i]`. -/
theorem lem_sa_second {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {s : ℕ} {f fHat : ℝ → ℂ} {C : ℝ}
    (hf : LinearPMap.IsArakiSmoothClass s f fHat C) (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (hDs : D.IsResolventTraceClass s) (R : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (hb_dom : ∀ i, b i ∈ D.domain) (hb_eig : ∀ i, D ⟨b i, hb_dom i⟩ = (lam i : ℂ) • b i) :
    iteratedDeriv 2 (fun t : ℝ ↦ (D.arakiFuncCalc hD R fHat t).operatorTrace) 0 =
      2 * ∑' i : ι, ∑' j : ι,
        ⟪b i, R (b j)⟫_ℂ * ⟪b j, R (b i)⟫_ℂ *
          Lagrange.hermiteGenocchi 2 f ![lam i, lam j, lam i] := by
  have h2 := (lem_sa_operatorTrace hf D hD hDs R 2).2
  rw [show ((2 : ℕ).factorial : ℂ) = 2 by norm_num] at h2
  rw [h2]
  have htc : D.arakiFuncCalcTerm hD R fHat 2 ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    LinearPMap.arakiFuncCalcTerm_mem_traceClass hf D hD R
      ((LinearPMap.isResolventTraceClass_iff D s).mp hDs) 2
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htc b]
  congr 1
  refine tsum_congr fun i ↦ ?_
  have hf_adm := hf.isArakiAdmissible
  rw [LinearPMap.arakiFuncCalcTerm_apply hf_adm D hD R 2 (b i)]
  have hint_ξ : Integrable (fun ξ : ℝ ↦ fHat ξ • D.arakiExpansionalTerm hD R ξ 2 (b i)) := by
    refine Integrable.mono'
      ((hf_adm.integrable_moment 2).const_mul ((‖R‖ ^ 2 / 2) * ‖b i‖))
      (hf_adm.aestronglyMeasurable.smul
        (LinearPMap.continuous_arakiExpansionalTerm_apply D hD R 2
          (b i)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_smul]
    calc ‖fHat ξ‖ * ‖D.arakiExpansionalTerm hD R ξ 2 (b i)‖
        ≤ ‖fHat ξ‖ * (((|ξ| * ‖R‖) ^ 2 / ((2 : ℕ).factorial : ℝ)) * ‖b i‖) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
            (LinearPMap.norm_arakiExpansionalTerm_le D hD R ξ 2) (norm_nonneg _))
      _ = (‖R‖ ^ 2 / 2) * ‖b i‖ * (‖fHat ξ‖ * |ξ| ^ 2) := by
          rw [mul_pow, Nat.factorial_two]; norm_num; ring
  have hpull_ξ : ⟪b i, ∫ ξ : ℝ, fHat ξ • D.arakiExpansionalTerm hD R ξ 2 (b i)⟫_ℂ =
      ∫ ξ : ℝ, ⟪b i, fHat ξ • D.arakiExpansionalTerm hD R ξ 2 (b i)⟫_ℂ := by
    change (innerSL ℂ (b i)) _ = _
    rw [← (innerSL ℂ (b i)).integral_comp_comm hint_ξ]
    rfl
  rw [hpull_ξ]
  let c : ι → ℂ := fun j ↦ ⟪b i, R (b j)⟫_ℂ * ⟪b j, R (b i)⟫_ℂ
  have hc_summable : Summable (fun j : ι ↦ ‖c j‖) := by
    have hb_sum := b.summable_norm_inner_mul_norm (b.repr (R (b i))) (R.adjoint (b i))
    refine hb_sum.congr fun j ↦ ?_
    dsimp only [c]
    rw [b.repr_apply_apply, norm_mul, mul_comm ‖⟪b i, R (b j)⟫_ℂ‖,
      ← ContinuousLinearMap.adjoint_inner_left R (b j) (b i),
      norm_inner_symm (R.adjoint (b i)) (b j), mul_comm]
  have hrepr_sum : Summable (fun j : ι ↦ ‖(b.repr (R (b i))) j‖ ^ ((2 : ℝ≥0∞).toReal)) :=
    (b.repr (R (b i))).2.summable (by norm_num)
  let S : Set ι :=
    Function.support (fun j : ι ↦ ‖(b.repr (R (b i))) j‖ ^ ((2 : ℝ≥0∞).toReal))
  have hS_cnt : S.Countable := Summable.countable_support hrepr_sum
  have : Countable S := hS_cnt.to_subtype
  have hS_zero : ∀ j : ι, j ∉ S → ⟪b j, R (b i)⟫_ℂ = 0 := fun j hj ↦ by
    rw [Function.mem_support, ne_eq, not_not, ENNReal.toReal_ofNat, Real.rpow_two,
      sq_eq_zero_iff, norm_eq_zero, b.repr_apply_apply] at hj
    exact hj
  have hc_zero : ∀ j : ι, j ∉ S → c j = 0 := fun j hj ↦ by
    simp [c, hS_zero j hj]
  have hpt_sum (ξ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
      HasSum (fun j : S ↦ c j * Complex.exp (I * (ξ : ℂ) *
          ((Lagrange.simplexBarycenter (E := ℝ) ![lam i, lam j, lam i] u : ℝ) : ℂ)))
        ⟪b i, D.dysonChain hD R ξ (LinearPMap.simplexWeights u) (b i)⟫_ℂ := by
    let sw := LinearPMap.simplexWeights u
    have hrepr : HasSum (fun j : ι ↦ ⟪b j, R (b i)⟫_ℂ • b j) (R (b i)) :=
      (b.hasSum_repr (R (b i))).congr_fun fun j ↦ by rw [b.repr_apply_apply]
    let L : H →L[ℂ] ℂ :=
      Complex.exp (I * ((sw 0 + sw 2 : ℝ) : ℂ) * (ξ : ℂ) * (lam i : ℂ)) •
        ((innerSL ℂ (R.adjoint (b i))).comp (D.expUnitary hD (sw 1 * ξ)))
    have hL_sum : HasSum (fun j : ι ↦ L (⟪b j, R (b i)⟫_ℂ • b j)) (L (R (b i))) :=
      hrepr.mapL L
    have hL_val : L (R (b i)) = ⟪b i, D.dysonChain hD R ξ sw (b i)⟫_ℂ := by
      dsimp only [L]
      rw [LinearPMap.dysonChain_succ, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, LinearPMap.dysonChain_succ,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        LinearPMap.dysonChain_zero, show Fin.tail sw 0 = sw 1 from rfl,
        show Fin.tail (Fin.tail sw) 0 = sw 2 from rfl,
        LinearPMap.expUnitary_apply_of_apply_eq_smul hD (hb_dom i) (hb_eig i) (sw 2 * ξ),
        ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
        ContinuousLinearMap.map_smul,
        expUnitary_inner_left hD (hb_dom i) (hb_eig i) (sw 0 * ξ),
        smul_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left,
        inner_smul_right, smul_eq_mul]
      rw [← mul_assoc (Complex.exp _), ← Complex.exp_add]
      congr 1
      have hexp : I * ((sw 0 * ξ : ℝ) : ℂ) * (lam i : ℂ) +
          I * ((sw 2 * ξ : ℝ) : ℂ) * (lam i : ℂ) =
          I * ((sw 0 + sw 2 : ℝ) : ℂ) * (ξ : ℂ) * (lam i : ℂ) := by push_cast; ring
      rw [hexp]
    have hL_term (j : ι) : L (⟪b j, R (b i)⟫_ℂ • b j) =
        c j * Complex.exp
          (I * (ξ : ℂ) *
            ((Lagrange.simplexBarycenter (E := ℝ) ![lam i, lam j, lam i] u : ℝ) : ℂ)) := by
      dsimp only [L, c]
      rw [L.map_smul]
      change ⟪b j, R (b i)⟫_ℂ * (Complex.exp
          (I * ((sw 0 + sw 2 : ℝ) : ℂ) * (ξ : ℂ) * (lam i : ℂ)) *
          ⟪R.adjoint (b i), D.expUnitary hD (sw 1 * ξ) (b j)⟫_ℂ) = _
      rw [ContinuousLinearMap.adjoint_inner_left,
        LinearPMap.expUnitary_apply_of_apply_eq_smul hD (hb_dom j) (hb_eig j) (sw 1 * ξ),
        ContinuousLinearMap.map_smul, inner_smul_right]
      have hbary : Lagrange.simplexBarycenter (E := ℝ) ![lam i, lam j, lam i] u =
          sw 0 * lam i + sw 1 * lam j + sw 2 * lam i := by
        have hsw0 : sw 0 = 1 - (u 0 + u 1) := by
          rw [show sw 0 = 1 - ∑ k : Fin 2, u k from LinearPMap.simplexWeights_zero u,
            Fin.sum_univ_two]
        have hsw1 : sw 1 = u 0 := LinearPMap.simplexWeights_succ u 0
        have hsw2 : sw 2 = u 1 := LinearPMap.simplexWeights_succ u 1
        rw [Lagrange.simplexBarycenter_apply, hsw0, hsw1, hsw2]
        simp only [Fin.sum_univ_two, smul_eq_mul]
        change (1 - (u 0 + u 1)) * lam i + (u 0 * lam j + u 1 * lam i) = _
        ring
      rw [hbary, show I * (ξ : ℂ) * ((sw 0 * lam i + sw 1 * lam j + sw 2 * lam i : ℝ) : ℂ) =
          I * ((sw 0 + sw 2 : ℝ) : ℂ) * (ξ : ℂ) * (lam i : ℂ) +
            I * ((sw 1 * ξ : ℝ) : ℂ) * (lam j : ℂ) by push_cast; ring,
        Complex.exp_add]
      ring
    rw [← hL_val]
    have hsupp : Function.support (fun j : ι ↦ L (⟪b j, R (b i)⟫_ℂ • b j)) ⊆ S :=
      fun j hj ↦ by
        by_contra hnot
        exact hj (by dsimp only; rw [hL_term j, hc_zero j hnot, zero_mul])
    rw [← hasSum_subtype_iff_of_support_subset hsupp] at hL_sum
    exact hL_sum.congr_fun fun ⟨j, _⟩ ↦ (hL_term j).symm
  have hu_sum (ξ : ℝ) :
      HasSum (fun j : S ↦ c j * ∫ u in TauCeti.fullSimplex 2,
          Complex.exp (I * (ξ : ℂ) *
            ((Lagrange.simplexBarycenter (E := ℝ) ![lam i, lam j, lam i] u : ℝ) : ℂ)))
        (∫ u in TauCeti.fullSimplex 2,
          ⟪b i, D.dysonChain hD R ξ (LinearPMap.simplexWeights u) (b i)⟫_ℂ) := by
    have hdom := hasSum_integral_of_dominated_convergence
      (μ := volume.restrict (TauCeti.fullSimplex 2))
      (F := fun (j : S) u ↦ c j * Complex.exp
        (I * (ξ : ℂ) * ((Lagrange.simplexBarycenter (E := ℝ) ![lam i, lam j, lam i] u : ℝ) : ℂ)))
      (f := fun u ↦ ⟪b i, D.dysonChain hD R ξ (LinearPMap.simplexWeights u) (b i)⟫_ℂ)
      (bound := fun (j : S) _ ↦ ‖c j‖)
      (fun j ↦ (Continuous.aestronglyMeasurable (by
        have := Lagrange.continuous_simplexBarycenter (E := ℝ) ![lam i, lam j, lam i]
        fun_prop)).restrict)
      (fun j ↦ Eventually.of_forall fun u ↦ by
        rw [norm_mul,
          show I * (ξ : ℂ) * ((Lagrange.simplexBarycenter (E := ℝ)
              ![lam i, lam j, lam i] u : ℝ) : ℂ) =
            ((ξ * Lagrange.simplexBarycenter (E := ℝ)
              ![lam i, lam j, lam i] u : ℝ) : ℂ) * I by
              push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one])
      (Eventually.of_forall fun _ ↦ hc_summable.subtype (· ∈ S))
      (integrableOn_const (TauCeti.isCompact_fullSimplex 2).measure_ne_top)
      (Eventually.of_forall fun u ↦ hpt_sum ξ u)
    refine hdom.congr_fun fun j ↦ ?_
    rw [integral_const_mul]
  have hξ_sum :
      HasSum (fun j : S ↦ c j * ∫ ξ : ℝ, fHat ξ * (I * (ξ : ℂ)) ^ 2 *
          ∫ u in TauCeti.fullSimplex 2, Complex.exp
            (I * (ξ : ℂ) *
              ((Lagrange.simplexBarycenter (E := ℝ) ![lam i, lam j, lam i] u : ℝ) : ℂ)))
        (∫ ξ : ℝ, ⟪b i, fHat ξ • D.arakiExpansionalTerm hD R ξ 2 (b i)⟫_ℂ) := by
    have hdom := hasSum_integral_of_dominated_convergence
      (μ := volume)
      (F := fun (j : S) ξ ↦ fHat ξ * (I * (ξ : ℂ)) ^ 2 * (c j * ∫ u in TauCeti.fullSimplex 2,
        Complex.exp (I * (ξ : ℂ) *
          ((Lagrange.simplexBarycenter (E := ℝ) ![lam i, lam j, lam i] u : ℝ) : ℂ))))
      (f := fun ξ ↦ ⟪b i, fHat ξ • D.arakiExpansionalTerm hD R ξ 2 (b i)⟫_ℂ)
      (bound := fun (j : S) ξ ↦ ‖c j‖ * (‖fHat ξ‖ * |ξ| ^ 2))
      (fun j ↦ by
        have hcont : Continuous (fun ξ : ℝ ↦ (I * (ξ : ℂ)) ^ 2 * (c j *
            ∫ u in TauCeti.fullSimplex 2, Complex.exp (I * (ξ : ℂ) *
              ((Lagrange.simplexBarycenter (E := ℝ) ![lam i, lam j, lam i] u : ℝ) : ℂ)))) := by
          refine Continuous.mul (by fun_prop) (continuous_const.mul ?_)
          refine continuous_of_dominated
            (bound := fun _ ↦ (1 : ℝ)) (fun ξ ↦ (Continuous.aestronglyMeasurable (by
              have := Lagrange.continuous_simplexBarycenter (E := ℝ) ![lam i, lam j, lam i]
              fun_prop)).restrict)
            (fun ξ ↦ Eventually.of_forall fun u ↦ by
              rw [show I * (ξ : ℂ) * ((Lagrange.simplexBarycenter (E := ℝ)
                    ![lam i, lam j, lam i] u : ℝ) : ℂ) =
                  ((ξ * Lagrange.simplexBarycenter (E := ℝ)
                    ![lam i, lam j, lam i] u : ℝ) : ℂ) * I by
                    push_cast; ring,
                Complex.norm_exp_ofReal_mul_I])
            (integrableOn_const (TauCeti.isCompact_fullSimplex 2).measure_ne_top)
            (Eventually.of_forall fun u ↦ by
              have := Lagrange.continuous_simplexBarycenter (E := ℝ) ![lam i, lam j, lam i]
              fun_prop)
        exact (hf_adm.aestronglyMeasurable.mul hcont.aestronglyMeasurable).congr
          (Eventually.of_forall fun ξ ↦ by dsimp only; rw [Pi.mul_apply, ← mul_assoc]))
      (fun j ↦ Eventually.of_forall fun ξ ↦ by
        rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_mul, norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        have hint_le : ‖∫ u in TauCeti.fullSimplex 2, Complex.exp (I * (ξ : ℂ) *
            ((Lagrange.simplexBarycenter (E := ℝ) ![lam i, lam j, lam i] u : ℝ) : ℂ))‖ ≤ 1 := by
          refine (norm_setIntegral_le_of_norm_le_const
            (TauCeti.isCompact_fullSimplex 2).measure_lt_top fun u _ ↦ by
              rw [show I * (ξ : ℂ) * ((Lagrange.simplexBarycenter (E := ℝ)
                    ![lam i, lam j, lam i] u : ℝ) : ℂ) =
                  ((ξ * Lagrange.simplexBarycenter (E := ℝ)
                    ![lam i, lam j, lam i] u : ℝ) : ℂ) * I by
                    push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]).trans ?_
          rw [TauCeti.volume_real_fullSimplex 2, one_mul, Nat.factorial_two]
          norm_num
        calc ‖fHat ξ‖ * |ξ| ^ 2 * (‖c j‖ * ‖∫ u in TauCeti.fullSimplex 2, _‖)
            ≤ ‖fHat ξ‖ * |ξ| ^ 2 * (‖c j‖ * 1) := by gcongr
          _ = ‖c j‖ * (‖fHat ξ‖ * |ξ| ^ 2) := by ring)
      (Eventually.of_forall fun ξ ↦ (hc_summable.subtype (· ∈ S)).mul_right (‖fHat ξ‖ * |ξ| ^ 2))
      (((hf_adm.integrable_moment 2).const_mul (∑' j : S, ‖c j‖)).congr
        (Eventually.of_forall fun ξ ↦ by
          exact ((hc_summable.subtype (· ∈ S)).tsum_mul_right (‖fHat ξ‖ * |ξ| ^ 2)).symm))
      (Eventually.of_forall fun ξ ↦ by
        have hcont_u : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦
            D.dysonChain hD R ξ (LinearPMap.simplexWeights u) (b i)) :=
          (LinearPMap.continuous_dysonChain_apply D hD R (b i)).comp
            ((LinearPMap.continuous_simplexWeights 2).prodMk continuous_const)
        have hint_u : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
            D.dysonChain hD R ξ (LinearPMap.simplexWeights u) (b i))
            (volume.restrict (TauCeti.fullSimplex 2)) :=
          hcont_u.continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex 2)
        have hpull_u : ⟪b i, ∫ u in TauCeti.fullSimplex 2,
              D.dysonChain hD R ξ (LinearPMap.simplexWeights u) (b i)⟫_ℂ =
            ∫ u in TauCeti.fullSimplex 2,
              ⟪b i, D.dysonChain hD R ξ (LinearPMap.simplexWeights u) (b i)⟫_ℂ := by
          change (innerSL ℂ (b i)) _ = _
          rw [← (innerSL ℂ (b i)).integral_comp_comm hint_u]
          rfl
        rw [inner_smul_right, LinearPMap.arakiExpansionalTerm_apply, inner_smul_right, hpull_u]
        have hsm := (hu_sum ξ).const_smul (fHat ξ * (I * (ξ : ℂ)) ^ 2)
        simp only [smul_eq_mul, ← mul_assoc] at hsm ⊢
        exact hsm)
    refine hdom.congr_fun fun j ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ by ring)
  have hS_full : HasSum (fun j : ι ↦ c j * Lagrange.hermiteGenocchi 2 f ![lam i, lam j, lam i])
      (∫ ξ : ℝ, ⟪b i, fHat ξ • D.arakiExpansionalTerm hD R ξ 2 (b i)⟫_ℂ) := by
    have hsupp : Function.support
        (fun j : ι ↦ c j * Lagrange.hermiteGenocchi 2 f ![lam i, lam j, lam i]) ⊆ S :=
      fun j hj ↦ by
        by_contra hnot
        exact hj (by dsimp only; rw [hc_zero j hnot, zero_mul])
    rw [← hasSum_subtype_iff_of_support_subset hsupp]
    refine hξ_sum.congr_fun fun j ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hermiteGenocchi_eq_integral_fourier hf_adm 2 ![lam i, lam j, lam i]]
  exact hS_full.tsum_eq.symm

/-- On any Hilbert space with a finite orthonormal basis `b : OrthonormalBasis ι ℂ H`,
`D.IsResolventTraceClass s` holds automatically for every `s : ℕ`. -/
theorem isResolventTraceClass_of_orthonormalBasis {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    (D : H →ₗ.[ℂ] H) (s : ℕ) : D.IsResolventTraceClass s := by
  rw [LinearPMap.isResolventTraceClass_iff]
  have hid : (1 : H →L[ℂ] H) = ∑ i : ι, InnerProductSpace.rankOne ℂ (b i) (b i) := by
    ext x
    simp only [one_apply_eq_self, FunLike.coe_sum, Finset.sum_apply,
      InnerProductSpace.rankOne_apply]
    exact (b.sum_repr' x).symm
  have h1 : (1 : H →L[ℂ] H) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    rw [hid]
    exact Submodule.sum_mem _ fun i _ ↦ ContinuousLinearMap.rankOne_mem_traceClass (b i) (b i)
  rw [show (D.resolvent I) ^ s = ((D.resolvent I) ^ s).comp (1 : H →L[ℂ] H) by ext x; simp]
  exact TauCeti.OperatorIdealFamily.comp_left_mem_finiteSubmodule ((D.resolvent I) ^ s) h1

/-- Iterated unconditional series `∑' i_0, ∑' i_1, ..., ∑' i_{n-1}, F (i_0, ..., i_{n-1})`
over `Fin n → ι`. -/
@[expose] def iteratedTsum {ι : Type*} : (n : ℕ) → ((Fin n → ι) → ℂ) → ℂ
  | 0, F => F Fin.elim0
  | n + 1, F => ∑' i : ι, iteratedTsum n (fun h ↦ F (Fin.cons i h))

/-- Unfolding equation for `iteratedTsum` at `0`. -/
theorem iteratedTsum_zero {ι : Type*} (F : (Fin 0 → ι) → ℂ) :
    iteratedTsum 0 F = F Fin.elim0 := rfl

/-- Unfolding equation for `iteratedTsum` at `n + 1`. -/
theorem iteratedTsum_succ {ι : Type*} (n : ℕ) (F : (Fin (n + 1) → ι) → ℂ) :
    iteratedTsum (n + 1) F = ∑' i : ι, iteratedTsum n (fun h ↦ F (Fin.cons i h)) := rfl

/-- Pointwise congruence for `iteratedTsum`. -/
theorem iteratedTsum_congr {ι : Type*} :
    ∀ {n : ℕ} {F G : (Fin n → ι) → ℂ}, (∀ h, F h = G h) → iteratedTsum n F = iteratedTsum n G
  | 0, _, _, hFG => hFG Fin.elim0
  | _ + 1, _, _, hFG => tsum_congr fun i ↦ iteratedTsum_congr fun h ↦ hFG (Fin.cons i h)

private lemma c_tsum_mul_left {α : Type*} (c : ℂ) (f : α → ℂ) :
    (∑' i : α, c * f i) = c * ∑' i : α, f i := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hs : Summable f
    · exact hs.tsum_mul_left c
    · have hns : ¬ Summable (fun i ↦ c * f i) := fun h ↦
        hs ((h.mul_left c⁻¹).congr fun i ↦ by simp [hc])
      rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hns, mul_zero]

/-- Pull a constant scalar factor out of `iteratedTsum` without assuming joint summability. -/
theorem iteratedTsum_mul_left {ι : Type*} :
    ∀ (n : ℕ) (c : ℂ) (F : (Fin n → ι) → ℂ),
      iteratedTsum n (fun h ↦ c * F h) = c * iteratedTsum n F
  | 0, _, _ => rfl
  | n + 1, c, F => by simp only [iteratedTsum_succ, iteratedTsum_mul_left n c, c_tsum_mul_left]

/-- On a finite index type `[Fintype ι]`, `iteratedTsum n F` equals the finite sum over
`Fin n → ι`. -/
theorem iteratedTsum_eq_sum {ι : Type*} [Fintype ι] :
    ∀ (n : ℕ) (F : (Fin n → ι) → ℂ), iteratedTsum n F = ∑ h : Fin n → ι, F h
  | 0, F => by rw [iteratedTsum_zero, Fintype.sum_unique]; rfl
  | n + 1, F => by
      rw [iteratedTsum_succ, tsum_fintype]
      simp_rw [iteratedTsum_eq_sum n]
      let e : (ι × (Fin n → ι)) ≃ (Fin (n + 1) → ι) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun h ↦ (h 0, Fin.tail h)
          left_inv := fun p ↦ Prod.ext rfl (by simp)
          right_inv := fun h ↦ Fin.cons_self_tail h }
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma integrable_dyson_simplex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) {n m : ℕ} (sw : EuclideanSpace ℝ (Fin (n + 1)) → Fin (m + 1) → ℝ)
    (hsw : Continuous sw) (θ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hθ : Continuous θ)
    (v : H) (ξ : ℝ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin (n + 1)) ↦
      Complex.exp (I * (ξ : ℂ) * (θ u : ℂ)) • D.dysonChain hD R ξ (sw u) v)
      (volume.restrict (TauCeti.fullSimplex (n + 1))) := by
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin (n + 1)) ↦
      Complex.exp (I * (ξ : ℂ) * (θ u : ℂ)) • D.dysonChain hD R ξ (sw u) v) :=
    Continuous.smul (by fun_prop)
      ((LinearPMap.continuous_dysonChain_apply D hD R v).comp (hsw.prodMk continuous_const))
  exact hcont.continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex (n + 1))

private lemma integrable_fourier_dyson_simplex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f fHat : ℝ → ℂ} {C : ℝ}
    (hf_adm : LinearPMap.IsArakiAdmissible f fHat C) {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) {n m : ℕ} (sw : EuclideanSpace ℝ (Fin (n + 1)) → Fin (m + 1) → ℝ)
    (hsw : Continuous sw) (θ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hθ : Continuous θ)
    (v : H) :
    Integrable (fun ξ : ℝ ↦ (fHat ξ * (I * (ξ : ℂ)) ^ (n + 1)) •
      ∫ u in TauCeti.fullSimplex (n + 1),
        Complex.exp (I * (ξ : ℂ) * (θ u : ℂ)) • D.dysonChain hD R ξ (sw u) v) := by
  have hG_cont : Continuous (fun ξ : ℝ ↦ ∫ u in TauCeti.fullSimplex (n + 1),
      Complex.exp (I * (ξ : ℂ) * (θ u : ℂ)) • D.dysonChain hD R ξ (sw u) v) := by
    refine continuous_of_dominated (bound := fun _ ↦ ‖R‖ ^ m * ‖v‖) ?_ ?_
      (integrableOn_const (TauCeti.isCompact_fullSimplex (n + 1)).measure_ne_top) ?_
    · intro ξ
      exact ((Continuous.smul (by fun_prop)
        ((LinearPMap.continuous_dysonChain_apply D hD R v).comp
          (hsw.prodMk continuous_const))).aestronglyMeasurable).restrict
    · intro ξ; refine Eventually.of_forall fun u ↦ ?_
      rw [norm_smul,
        show I * (ξ : ℂ) * (θ u : ℂ) = ((ξ * θ u : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (LinearPMap.norm_dysonChain_le D hD R ξ (sw u)) (norm_nonneg _))
    · refine Eventually.of_forall fun u ↦ Continuous.smul (by fun_prop) ?_
      exact (LinearPMap.continuous_dysonChain_apply D hD R v).comp
        (continuous_const.prodMk continuous_id)
  refine Integrable.mono' ((hf_adm.integrable_moment (n + 1)).const_mul (‖R‖ ^ m * ‖v‖))
    ((hf_adm.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))).smul
      hG_cont.aestronglyMeasurable) (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_smul, norm_mul, norm_pow, norm_mul, norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hG_le : ‖∫ u in TauCeti.fullSimplex (n + 1),
      Complex.exp (I * (ξ : ℂ) * (θ u : ℂ)) • D.dysonChain hD R ξ (sw u) v‖ ≤
      ‖R‖ ^ m * ‖v‖ := by
    refine (norm_setIntegral_le_of_norm_le_const (C := ‖R‖ ^ m * ‖v‖)
      (TauCeti.isCompact_fullSimplex (n + 1)).measure_lt_top fun u _ ↦ ?_).trans ?_
    · rw [norm_smul,
        show I * (ξ : ℂ) * (θ u : ℂ) = ((ξ * θ u : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (LinearPMap.norm_dysonChain_le D hD R ξ (sw u)) (norm_nonneg _))
    · rw [TauCeti.volume_real_fullSimplex (n + 1)]
      exact mul_le_of_le_one_right (by positivity)
        (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)))
  calc ‖fHat ξ‖ * |ξ| ^ (n + 1) * ‖∫ u in TauCeti.fullSimplex (n + 1), _‖
      ≤ ‖fHat ξ‖ * |ξ| ^ (n + 1) * (‖R‖ ^ m * ‖v‖) := by gcongr
    _ = ‖R‖ ^ m * ‖v‖ * (‖fHat ξ‖ * |ξ| ^ (n + 1)) := by ring

private lemma inner_fourier_dyson_simplex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f fHat : ℝ → ℂ} {C : ℝ}
    (hf_adm : LinearPMap.IsArakiAdmissible f fHat C) {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) {n m : ℕ} (sw : EuclideanSpace ℝ (Fin (n + 1)) → Fin (m + 1) → ℝ)
    (hsw : Continuous sw) (θ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hθ : Continuous θ)
    (w v : H) :
    ⟪w, ∫ ξ : ℝ, (fHat ξ * (I * (ξ : ℂ)) ^ (n + 1)) •
      ∫ u in TauCeti.fullSimplex (n + 1),
        Complex.exp (I * (ξ : ℂ) * (θ u : ℂ)) • D.dysonChain hD R ξ (sw u) v⟫_ℂ =
      ∫ ξ : ℝ, fHat ξ * (I * (ξ : ℂ)) ^ (n + 1) *
        ∫ u in TauCeti.fullSimplex (n + 1),
          Complex.exp (I * (ξ : ℂ) * (θ u : ℂ)) * ⟪w, D.dysonChain hD R ξ (sw u) v⟫_ℂ := by
  have hint_ξ := integrable_fourier_dyson_simplex hf_adm hD R sw hsw θ hθ v
  have hpull_ξ : ⟪w, ∫ ξ : ℝ, (fHat ξ * (I * (ξ : ℂ)) ^ (n + 1)) •
        ∫ u in TauCeti.fullSimplex (n + 1),
          Complex.exp (I * (ξ : ℂ) * (θ u : ℂ)) • D.dysonChain hD R ξ (sw u) v⟫_ℂ =
      ∫ ξ : ℝ, ⟪w, (fHat ξ * (I * (ξ : ℂ)) ^ (n + 1)) •
        ∫ u in TauCeti.fullSimplex (n + 1),
          Complex.exp (I * (ξ : ℂ) * (θ u : ℂ)) • D.dysonChain hD R ξ (sw u) v⟫_ℂ := by
    change (innerSL ℂ w) _ = _
    rw [← (innerSL ℂ w).integral_comp_comm hint_ξ]
    rfl
  rw [hpull_ξ]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have hint_u := integrable_dyson_simplex hD R sw hsw θ hθ v ξ
  have hpull_u : ⟪w, ∫ u in TauCeti.fullSimplex (n + 1),
        Complex.exp (I * (ξ : ℂ) * (θ u : ℂ)) • D.dysonChain hD R ξ (sw u) v⟫_ℂ =
      ∫ u in TauCeti.fullSimplex (n + 1),
        ⟪w, Complex.exp (I * (ξ : ℂ) * (θ u : ℂ)) • D.dysonChain hD R ξ (sw u) v⟫_ℂ := by
    change (innerSL ℂ w) _ = _
    rw [← (innerSL ℂ w).integral_comp_comm hint_u]
    rfl
  rw [inner_smul_right, hpull_u]
  congr 1
  refine setIntegral_congr_fun (TauCeti.isClosed_fullSimplex (n + 1)).measurableSet fun u _ ↦ ?_
  exact inner_smul_right _ _ _

private lemma dyson_iteratedTsum {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {f fHat : ℝ → ℂ} {C : ℝ}
    (hf_adm : LinearPMap.IsArakiAdmissible f fHat C) {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (hb_dom : ∀ i, b i ∈ D.domain)
    (hb_eig : ∀ i, D ⟨b i, hb_dom i⟩ = (lam i : ℂ) • b i) (n : ℕ) (a : ι) :
    ∀ (m : ℕ) (sw : EuclideanSpace ℝ (Fin (n + 1)) → Fin (m + 1) → ℝ), Continuous sw →
      ∀ (θ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), Continuous θ → ∀ (c : ι),
      ⟪R.adjoint (b c),
        ∫ ξ : ℝ, (fHat ξ * (I * (ξ : ℂ)) ^ (n + 1)) •
          ∫ u in TauCeti.fullSimplex (n + 1),
            Complex.exp (I * (ξ : ℂ) * (θ u : ℂ)) • D.dysonChain hD R ξ (sw u) (b a)⟫_ℂ =
        iteratedTsum m fun h : Fin m → ι ↦
          let g : Fin (m + 1) → ι := Fin.cons c h
          (∏ k : Fin m, ⟪b (g k.castSucc), R (b (g k.succ))⟫_ℂ) *
            ⟪b (g (Fin.last m)), R (b a)⟫_ℂ *
            ∫ ξ : ℝ, fHat ξ * (I * (ξ : ℂ)) ^ (n + 1) *
              ∫ u in TauCeti.fullSimplex (n + 1), Complex.exp (I * (ξ : ℂ) *
                ((θ u + (∑ j : Fin m, sw u j.castSucc * lam (h j)) +
                  sw u (Fin.last m) * lam a : ℝ) : ℂ))
  | 0, sw, hsw, θ, hθ, c => by
      rw [iteratedTsum_zero]
      dsimp only
      rw [Fin.prod_univ_zero, one_mul, Fin.last_zero, Fin.cons_zero,
        inner_fourier_dyson_simplex hf_adm hD R sw hsw θ hθ (R.adjoint (b c)) (b a)]
      have hterm (ξ : ℝ) (u : EuclideanSpace ℝ (Fin (n + 1))) :
          Complex.exp (I * (ξ : ℂ) * (θ u : ℂ)) *
              ⟪R.adjoint (b c), D.dysonChain hD R ξ (sw u) (b a)⟫_ℂ =
            ⟪b c, R (b a)⟫_ℂ * Complex.exp (I * (ξ : ℂ) *
              ((θ u + sw u 0 * lam a : ℝ) : ℂ)) := by
        rw [LinearPMap.dysonChain_zero,
          LinearPMap.expUnitary_apply_of_apply_eq_smul hD (hb_dom a) (hb_eig a) (sw u 0 * ξ),
          inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
          ← mul_assoc, ← Complex.exp_add, mul_comm _ ⟪b c, R (b a)⟫_ℂ]
        congr 2; push_cast; ring
      simp_rw [Fin.sum_univ_zero, add_zero, hterm, integral_const_mul]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      ring
  | m + 1, sw, hsw, θ, hθ, c => by
      rw [iteratedTsum_succ]
      set Y : H := ∫ ξ : ℝ, (fHat ξ * (I * (ξ : ℂ)) ^ (n + 1)) •
        ∫ u in TauCeti.fullSimplex (n + 1),
          Complex.exp (I * (ξ : ℂ) * (θ u : ℂ)) • D.dysonChain hD R ξ (sw u) (b a)
      have hrepr : HasSum (fun i : ι ↦ ⟪b i, R.adjoint (b c)⟫_ℂ • b i) (R.adjoint (b c)) :=
        (b.hasSum_repr (R.adjoint (b c))).congr_fun fun i ↦ by rw [b.repr_apply_apply]
      have hmap : HasSum (fun i : ι ↦ ⟪b i, R.adjoint (b c)⟫_ℂ * ⟪Y, b i⟫_ℂ)
          ⟪Y, R.adjoint (b c)⟫_ℂ := by
        simpa [innerSL_apply_apply, smul_eq_mul] using hrepr.mapL (innerSL ℂ Y)
      have hstar : HasSum (fun i : ι ↦ ⟪b c, R (b i)⟫_ℂ * ⟪b i, Y⟫_ℂ)
          ⟪R.adjoint (b c), Y⟫_ℂ := by
        simpa [star_mul', inner_conj_symm, ContinuousLinearMap.adjoint_inner_left,
          mul_comm] using hmap.star
      have hi_eq (i : ι) :
          ⟪b i, Y⟫_ℂ = iteratedTsum m fun h' : Fin m → ι ↦
            let g₁ : Fin (m + 1) → ι := Fin.cons i h'
            (∏ k : Fin m, ⟪b (g₁ k.castSucc), R (b (g₁ k.succ))⟫_ℂ) *
              ⟪b (g₁ (Fin.last m)), R (b a)⟫_ℂ *
              ∫ ξ : ℝ, fHat ξ * (I * (ξ : ℂ)) ^ (n + 1) *
                ∫ u in TauCeti.fullSimplex (n + 1), Complex.exp (I * (ξ : ℂ) *
                  ((θ u + sw u 0 * lam i +
                    (∑ j : Fin m, (Fin.tail (sw u)) j.castSucc * lam (h' j)) +
                    (Fin.tail (sw u)) (Fin.last m) * lam a : ℝ) : ℂ)) := by
        let sw' : EuclideanSpace ℝ (Fin (n + 1)) → Fin (m + 1) → ℝ := fun u ↦ Fin.tail (sw u)
        let θ' : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun u ↦ θ u + sw u 0 * lam i
        have hsw' : Continuous sw' :=
          continuous_pi fun j ↦ (continuous_apply j.succ).comp hsw
        have hθ' : Continuous θ' :=
          hθ.add (((continuous_apply (0 : Fin (m + 2))).comp hsw).mul continuous_const)
        rw [← dyson_iteratedTsum hf_adm hD R b lam hb_dom hb_eig n a m sw' hsw' θ' hθ' i]
        rw [inner_fourier_dyson_simplex hf_adm hD R sw hsw θ hθ (b i) (b a),
          inner_fourier_dyson_simplex hf_adm hD R sw' hsw' θ' hθ' (R.adjoint (b i)) (b a)]
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        congr 1
        refine setIntegral_congr_fun
          (TauCeti.isClosed_fullSimplex (n + 1)).measurableSet fun u _ ↦ ?_
        rw [LinearPMap.dysonChain_succ, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply,
          expUnitary_inner_left hD (hb_dom i) (hb_eig i) (sw u 0 * ξ),
          ContinuousLinearMap.adjoint_inner_left, ← mul_assoc, ← Complex.exp_add]
        congr 2; dsimp only [θ']; push_cast; ring
      rw [← hstar.tsum_eq]
      refine tsum_congr fun i ↦ ?_
      rw [hi_eq i, ← iteratedTsum_mul_left m]
      refine iteratedTsum_congr fun h' ↦ ?_
      dsimp only
      let g₁ : Fin (m + 1) → ι := Fin.cons i h'
      let g : Fin (m + 2) → ι := Fin.cons c (Fin.cons i h')
      have hprod : ⟪b c, R (b i)⟫_ℂ *
            ((∏ k : Fin m, ⟪b (g₁ k.castSucc), R (b (g₁ k.succ))⟫_ℂ) *
              ⟪b (g₁ (Fin.last m)), R (b a)⟫_ℂ) =
          (∏ k : Fin (m + 1), ⟪b (g k.castSucc), R (b (g k.succ))⟫_ℂ) *
            ⟪b (g (Fin.last (m + 1))), R (b a)⟫_ℂ := by
        rw [← mul_assoc, Fin.prod_univ_succ]; rfl
      have hphase (u : EuclideanSpace ℝ (Fin (n + 1))) :
          θ u + sw u 0 * lam i +
              (∑ j : Fin m, (Fin.tail (sw u)) j.castSucc * lam (h' j)) +
              (Fin.tail (sw u)) (Fin.last m) * lam a =
            θ u + (∑ j : Fin (m + 1),
              sw u j.castSucc * lam ((Fin.cons i h' : Fin (m + 1) → ι) j)) +
              sw u (Fin.last (m + 1)) * lam a := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.castSucc_succ, Fin.cons_succ]
        change _ = θ u +
          (sw u 0 * lam i + ∑ j : Fin m, (Fin.tail (sw u)) j.castSucc * lam (h' j)) +
          (Fin.tail (sw u)) (Fin.last m) * lam a
        ring
      simp_rw [hphase]
      rw [← mul_assoc, hprod]

/-- **Lemma 7.3** (Section 7, lines 1455–1470) on general (possibly infinite-dimensional)
Hilbert spaces: for an `s`-summable self-adjoint operator `D` with orthonormal eigenbasis
`b : HilbertBasis ι ℂ H` and eigenvalues `lam : ι → ℝ`, bounded perturbation `R`, and `f ∈ ℰ^s`,
`(d^{n+1}/dt^{n+1}) tr f(D + t R)|_{t=0}` equals
`(n + 1)! * iteratedTsum (n + 1) (fun g ↦ (∏_k R_{g_k, g_{k+1}}) *`
`f[λ_{g_0}, ..., λ_{g_n}, λ_{g_0}])`.
(Note: line 1459 of the source paper writes `f'[λ_{i₁}, ..., λ_{iₙ}]`, while line 1468 of its
proof establishes this exact `(n + 1)`-node order-`n` Hermite–Genocchi formula.) -/
theorem lem_sa {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {s : ℕ} {f fHat : ℝ → ℂ} {C : ℝ}
    (hf : LinearPMap.IsArakiSmoothClass s f fHat C) (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (hDs : D.IsResolventTraceClass s) (R : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (hb_dom : ∀ i, b i ∈ D.domain) (hb_eig : ∀ i, D ⟨b i, hb_dom i⟩ = (lam i : ℂ) • b i)
    (n : ℕ) :
    iteratedDeriv (n + 1) (fun t : ℝ ↦ (D.arakiFuncCalc hD R fHat t).operatorTrace) 0 =
      ((n + 1).factorial : ℂ) * iteratedTsum (n + 1) fun g : Fin (n + 1) → ι ↦
        (∏ k : Fin (n + 1),
          ⟪b (g k), R (b (g ⟨(k.1 + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩))⟫_ℂ) *
        Lagrange.hermiteGenocchi (n + 1) f (Fin.snoc (fun k ↦ lam (g k)) (lam (g 0))) := by
  have hderiv := (lem_sa_operatorTrace hf D hD hDs R (n + 1)).2
  rw [hderiv]
  congr 1
  have htc : D.arakiFuncCalcTerm hD R fHat (n + 1) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    LinearPMap.arakiFuncCalcTerm_mem_traceClass hf D hD R
      ((LinearPMap.isResolventTraceClass_iff D s).mp hDs) (n + 1)
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htc b,
    iteratedTsum_succ]
  refine tsum_congr fun a ↦ ?_
  have hf_adm := hf.isArakiAdmissible
  let sw₀ : EuclideanSpace ℝ (Fin (n + 1)) → Fin (n + 2) → ℝ := LinearPMap.simplexWeights
  let θ₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun _ ↦ 0
  have hsw₀ : Continuous sw₀ := LinearPMap.continuous_simplexWeights (n + 1)
  have hterm_rw : D.arakiFuncCalcTerm hD R fHat (n + 1) (b a) =
      ∫ ξ : ℝ, (fHat ξ * (I * (ξ : ℂ)) ^ (n + 1)) • ∫ u in TauCeti.fullSimplex (n + 1),
        Complex.exp (I * (ξ : ℂ) * (θ₀ u : ℂ)) • D.dysonChain hD R ξ (sw₀ u) (b a) := by
    rw [LinearPMap.arakiFuncCalcTerm_apply hf_adm D hD R (n + 1) (b a)]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [LinearPMap.arakiExpansionalTerm_apply, smul_smul]
    congr 1
    exact setIntegral_congr_fun (TauCeti.isClosed_fullSimplex (n + 1)).measurableSet fun u _ ↦ by
      simp [θ₀, sw₀]
  let sw₁ : EuclideanSpace ℝ (Fin (n + 1)) → Fin (n + 1) → ℝ :=
    fun u ↦ Fin.tail (LinearPMap.simplexWeights u)
  let θ₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun u ↦ (LinearPMap.simplexWeights u) 0 * lam a
  have hsw₁ : Continuous sw₁ := continuous_pi fun j ↦ (continuous_apply j.succ).comp hsw₀
  have hθ₁ : Continuous θ₁ := ((continuous_apply (0 : Fin (n + 2))).comp hsw₀).mul continuous_const
  rw [hterm_rw, inner_fourier_dyson_simplex hf_adm hD R sw₀ hsw₀ θ₀ continuous_const (b a) (b a)]
  have hinner_eq : (∫ ξ : ℝ, fHat ξ * (I * (ξ : ℂ)) ^ (n + 1) *
        ∫ u in TauCeti.fullSimplex (n + 1),
          Complex.exp (I * (ξ : ℂ) * (θ₀ u : ℂ)) *
            ⟪b a, D.dysonChain hD R ξ (sw₀ u) (b a)⟫_ℂ) =
      ⟪R.adjoint (b a), ∫ ξ : ℝ, (fHat ξ * (I * (ξ : ℂ)) ^ (n + 1)) •
        ∫ u in TauCeti.fullSimplex (n + 1),
          Complex.exp (I * (ξ : ℂ) * (θ₁ u : ℂ)) •
            D.dysonChain hD R ξ (sw₁ u) (b a)⟫_ℂ := by
    rw [inner_fourier_dyson_simplex hf_adm hD R sw₁ hsw₁ θ₁ hθ₁ (R.adjoint (b a)) (b a)]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    congr 1
    refine setIntegral_congr_fun (TauCeti.isClosed_fullSimplex (n + 1)).measurableSet fun u _ ↦ ?_
    simp only [θ₀, sw₀, θ₁, sw₁, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [LinearPMap.dysonChain_succ, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,
      expUnitary_inner_left hD (hb_dom a) (hb_eig a) ((LinearPMap.simplexWeights u) 0 * ξ),
      ContinuousLinearMap.adjoint_inner_left]
    congr 2; push_cast; ring
  rw [hinner_eq, dyson_iteratedTsum hf_adm hD R b lam hb_dom hb_eig n a n sw₁ hsw₁ θ₁ hθ₁ a]
  refine iteratedTsum_congr fun h ↦ ?_
  dsimp only
  set g : Fin (n + 1) → ι := Fin.cons a h
  have hprod_cyc : (∏ k : Fin n, ⟪b (g k.castSucc), R (b (g k.succ))⟫_ℂ) *
        ⟪b (g (Fin.last n)), R (b a)⟫_ℂ =
      ∏ k : Fin (n + 1),
        ⟪b (g k), R (b (g ⟨(k.1 + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩))⟫_ℂ := by
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hmod : (k.castSucc.1 + 1) % (n + 1) = k.castSucc.1 + 1 :=
        Nat.mod_eq_of_lt (Nat.succ_lt_succ k.isLt)
      have hfin : (⟨(k.castSucc.1 + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ :
          Fin (n + 1)) = k.succ := Fin.ext hmod
      rw [hfin]
    · have hlast_mod : ((Fin.last n).1 + 1) % (n + 1) = 0 := by simp
      have hfin0 : (⟨((Fin.last n).1 + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ :
          Fin (n + 1)) = 0 := Fin.ext hlast_mod
      rw [hfin0]
      rfl
  have hbary_eq (u : EuclideanSpace ℝ (Fin (n + 1))) :
      θ₁ u + (∑ j : Fin n, sw₁ u j.castSucc * lam (h j)) + sw₁ u (Fin.last n) * lam a =
        Lagrange.simplexBarycenter (E := ℝ) (Fin.snoc (fun k ↦ lam (g k)) (lam (g 0))) u := by
    have hsw1_eq : θ₁ u + (∑ j : Fin n, sw₁ u j.castSucc * lam (h j)) +
          sw₁ u (Fin.last n) * lam a =
        (∑ j : Fin (n + 1), (LinearPMap.simplexWeights u) j.castSucc * lam (g j)) +
          (LinearPMap.simplexWeights u) (Fin.last (n + 1)) * lam a := by
      dsimp only [θ₁, sw₁]
      conv_rhs =>
        arg 1; rw [Fin.sum_univ_succ]
      simp only [Fin.castSucc_zero, g, Fin.cons_zero, Fin.castSucc_succ, Fin.cons_succ]
      change _ = (LinearPMap.simplexWeights u) 0 * lam a +
        (∑ j : Fin n, (Fin.tail (LinearPMap.simplexWeights u)) j.castSucc * lam (h j)) +
        (Fin.tail (LinearPMap.simplexWeights u)) (Fin.last n) * lam a
      ring
    rw [hsw1_eq]
    conv_lhs => arg 1; rw [Fin.sum_univ_succ]
    conv_rhs => rw [Lagrange.simplexBarycenter_apply]; arg 2; rw [Fin.sum_univ_castSucc]
    have hsnoc0 :
        Fin.snoc (α := fun _ ↦ ℝ) (fun k : Fin (n + 1) ↦ lam (g k)) (lam (g 0)) 0 =
          lam (g 0) := by
      rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl, Fin.snoc_castSucc]
    have hsnoc_succ (k : Fin n) :
        Fin.snoc (α := fun _ ↦ ℝ) (fun k : Fin (n + 1) ↦ lam (g k)) (lam (g 0))
          k.castSucc.succ = lam (g k.succ) := by
      rw [← Fin.castSucc_succ]
      exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ k.succ
    have hsnoc_last :
        Fin.snoc (α := fun _ ↦ ℝ) (fun k : Fin (n + 1) ↦ lam (g k)) (lam (g 0))
          (Fin.last n).succ = lam (g 0) := by
      rw [Fin.succ_last]
      exact Fin.snoc_last (α := fun _ ↦ ℝ) _ _
    simp_rw [hsnoc0, hsnoc_succ, hsnoc_last, Fin.castSucc_zero,
      LinearPMap.simplexWeights_zero, Fin.castSucc_succ, ← Fin.succ_last,
      LinearPMap.simplexWeights_succ, smul_eq_mul]
    have hg0 : g 0 = a := rfl
    simp_rw [hg0]
    ring
  simp_rw [hbary_eq, hprod_cyc]
  rw [hermiteGenocchi_eq_integral_fourier hf_adm (n + 1)]

/-- Finite-dimensional zeroth-order spectral action trace formula (Lemma 7.3 at `n = 0`):
`tr f(D) = ∑ i, f(lam i)`. -/
theorem lem_sa_finite_zero {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Fintype ι] {s : ℕ} {f fHat : ℝ → ℂ} {C : ℝ}
    (hf : LinearPMap.IsArakiSmoothClass s f fHat C) (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) (b : OrthonormalBasis ι ℂ H) (lam : ι → ℝ)
    (hb_dom : ∀ i, b i ∈ D.domain) (hb_eig : ∀ i, D ⟨b i, hb_dom i⟩ = (lam i : ℂ) • b i) :
    (D.arakiFuncCalc hD R fHat 0).operatorTrace = ∑ i : ι, f (lam i) := by
  simpa only [tsum_fintype, OrthonormalBasis.coe_toHilbertBasis] using
    lem_sa_zero hf D hD (isResolventTraceClass_of_orthonormalBasis b D s) R b.toHilbertBasis
      lam (fun i ↦ by simpa using hb_dom i) (fun i ↦ by simpa using hb_eig i)

/-- **Finite-dimensional Lemma 7.3** (Section 7, lines 1455–1470): for any
finite-dimensional orthonormal eigenbasis `b : OrthonormalBasis ι ℂ H` of `D`,
`(d^{n+1}/dt^{n+1}) tr f(D + t R)|_{t=0}` equals
`(n + 1)! ∑_g (∏_k R_{g_k, g_{k+1}}) * f[λ_{g_0}, ..., λ_{g_n}, λ_{g_0}]`.
(Note: line 1459 of the source paper writes `f'[λ_{i₁}, ..., λ_{iₙ}]`, while line 1468 of its
proof establishes this exact `(n + 1)`-node order-`n` Hermite–Genocchi formula.) -/
theorem lem_sa_finite {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Fintype ι] {s : ℕ} {f fHat : ℝ → ℂ} {C : ℝ}
    (hf : LinearPMap.IsArakiSmoothClass s f fHat C) (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) (b : OrthonormalBasis ι ℂ H) (lam : ι → ℝ)
    (hb_dom : ∀ i, b i ∈ D.domain) (hb_eig : ∀ i, D ⟨b i, hb_dom i⟩ = (lam i : ℂ) • b i)
    (n : ℕ) :
    iteratedDeriv (n + 1) (fun t : ℝ ↦ (D.arakiFuncCalc hD R fHat t).operatorTrace) 0 =
      ((n + 1).factorial : ℂ) * ∑ g : Fin (n + 1) → ι,
        (∏ k : Fin (n + 1),
          ⟪b (g k), R (b (g ⟨(k.1 + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩))⟫_ℂ) *
        Lagrange.hermiteGenocchi (n + 1) f (Fin.snoc (fun k ↦ lam (g k)) (lam (g 0))) := by
  simpa only [iteratedTsum_eq_sum, OrthonormalBasis.coe_toHilbertBasis] using
    lem_sa hf D hD (isResolventTraceClass_of_orthonormalBasis b D s) R b.toHilbertBasis
      lam (fun i ↦ by simpa using hb_dom i) (fun i ↦ by simpa using hb_eig i) n

end LemmaSA

/-! ### 4. Divided-difference symmetrization and Proposition 7.5 -/

section PropDerSA

/-- Second-order Hermite–Genocchi symmetrization identity:
for `f : ℝ → ℂ` of class `C^2`, `f[x, y, x] + f[y, x, y]` equals `f''(x)` when `x = y` and
`(f'(x) - f'(y)) / (x - y)` when `x ≠ y`. -/
theorem hermiteGenocchi_two_symm {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (x y : ℝ) :
    Lagrange.hermiteGenocchi 2 f ![x, y, x] + Lagrange.hermiteGenocchi 2 f ![y, x, y] =
      if x = y then iteratedDeriv 2 f x
      else (deriv f x - deriv f y) / ((x : ℂ) - (y : ℂ)) := by
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hconst : (![x, x, x] : Fin 3 → ℝ) = fun _ ↦ x := by
      ext k; fin_cases k <;> rfl
    rw [hconst, Lagrange.hermiteGenocchi_const_nodes, Nat.factorial_two, Nat.cast_ofNat,
      ← add_smul, Complex.real_smul]
    norm_num
  · simp only [hxy, ↓reduceIte]
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hσ1 : (![x, y, x] ∘ σ : Fin 3 → ℝ) = ![x, x, y] := by
      ext k; fin_cases k <;> simp [σ, Equiv.swap_apply_def]
    have hσ2 : (![y, x, y] ∘ σ : Fin 3 → ℝ) = ![y, y, x] := by
      ext k; fin_cases k <;> simp [σ, Equiv.swap_apply_def]
    have hperm1 : Lagrange.hermiteGenocchi 2 f ![x, y, x] =
        Lagrange.hermiteGenocchi 2 f ![x, x, y] := by
      rw [← hσ1, Lagrange.hermiteGenocchi_comp_perm]
    have hperm2 : Lagrange.hermiteGenocchi 2 f ![y, x, y] =
        Lagrange.hermiteGenocchi 2 f ![y, y, x] := by
      rw [← hσ2, Lagrange.hermiteGenocchi_comp_perm]
    have hh : ∀ t : ℝ, HasDerivWithinAt (iteratedDeriv 1 f) (iteratedDeriv 2 f t) Set.univ t :=
      fun t ↦ by
        have hd : DifferentiableAt ℝ (iteratedDeriv 1 f) t :=
          (hf.differentiable_iteratedDeriv 1 (by norm_num)).differentiableAt
        rw [iteratedDeriv_succ (n := 1)]
        exact hd.hasDerivAt.hasDerivWithinAt
    have hh' : ContinuousOn (iteratedDeriv 2 f)
        (convexHull ℝ (Set.range (![x, x, y] : Fin 3 → ℝ))) :=
      (hf.continuous_iteratedDeriv 2 le_rfl).continuousOn
    have hh'' : ContinuousOn (iteratedDeriv 2 f)
        (convexHull ℝ (Set.range (![y, y, x] : Fin 3 → ℝ))) :=
      (hf.continuous_iteratedDeriv 2 le_rfl).continuousOn
    have hstep1 := Lagrange.sub_smul_simplexAverage_deriv_tail_init (m := 1) convex_univ
      (fun _ ↦ Set.mem_univ _) (fun t _ ↦ hh t) hh'
    have hstep2 := Lagrange.sub_smul_simplexAverage_deriv_tail_init (m := 1) convex_univ
      (fun _ ↦ Set.mem_univ _) (fun t _ ↦ hh t) hh''
    have htail1 : Fin.tail (![x, x, y] : Fin 3 → ℝ) = ![x, y] := by
      ext k; fin_cases k <;> rfl
    have hinit1 : Fin.init (![x, x, y] : Fin 3 → ℝ) = fun _ ↦ x := by
      ext k; fin_cases k <;> rfl
    have htail2 : Fin.tail (![y, y, x] : Fin 3 → ℝ) = ![y, x] := by
      ext k; fin_cases k <;> rfl
    have hinit2 : Fin.init (![y, y, x] : Fin 3 → ℝ) = fun _ ↦ y := by
      ext k; fin_cases k <;> rfl
    rw [htail1, hinit1] at hstep1
    rw [htail2, hinit2] at hstep2
    change (y - x) • Lagrange.hermiteGenocchi 2 f ![x, x, y] =
        Lagrange.hermiteGenocchi 1 f ![x, y] - Lagrange.hermiteGenocchi 1 f (fun _ ↦ x) at hstep1
    change (x - y) • Lagrange.hermiteGenocchi 2 f ![y, y, x] =
        Lagrange.hermiteGenocchi 1 f ![y, x] - Lagrange.hermiteGenocchi 1 f (fun _ ↦ y) at hstep2
    have hswap12 :
        Lagrange.hermiteGenocchi 1 f ![y, x] = Lagrange.hermiteGenocchi 1 f ![x, y] := by
      rw [show (![y, x] : Fin 2 → ℝ) = ![x, y] ∘ Equiv.swap 0 1 by ext k; fin_cases k <;> simp,
        Lagrange.hermiteGenocchi_comp_perm]
    rw [Lagrange.hermiteGenocchi_const_nodes, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
      iteratedDeriv_one] at hstep1 hstep2
    rw [hswap12] at hstep2
    have hcomb : (y - x) • (Lagrange.hermiteGenocchi 2 f ![x, y, x] +
          Lagrange.hermiteGenocchi 2 f ![y, x, y]) =
        deriv f y - deriv f x := by
      rw [hperm1, hperm2, smul_add, hstep1,
        show (y - x) • Lagrange.hermiteGenocchi 2 f ![y, y, x] =
          -((x - y) • Lagrange.hermiteGenocchi 2 f ![y, y, x]) by
            rw [← neg_smul, neg_sub],
        hstep2]
      ring
    rw [Complex.real_smul, mul_comm] at hcomb
    have hne : ((y - x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hxy))
    have hdiv := eq_div_of_mul_eq hne hcomb
    rw [hdiv, Complex.ofReal_sub, ← neg_div_neg_eq]
    congr 1 <;> ring

/-- Embed a real vector `v : IccInt N → ℝ` into `EuclideanSpace ℂ (IccInt N)`. -/
@[expose] def finVecℂ {N : ℕ} (v : IccInt N → ℝ) : EuclideanSpace ℂ (IccInt N) :=
  (EuclideanSpace.equiv (IccInt N) ℂ).symm fun j ↦ (v j : ℂ)

theorem finVecℂ_def {N : ℕ} (v : IccInt N → ℝ) :
    finVecℂ v = (EuclideanSpace.equiv (IccInt N) ℂ).symm fun j ↦ (v j : ℂ) := rfl

@[simp, grind =]
theorem finVecℂ_apply {N : ℕ} (v : IccInt N → ℝ) (i : IccInt N) : finVecℂ v i = (v i : ℂ) := rfl

theorem finVecℂ_inner_basisFun {N : ℕ} (v : IccInt N → ℝ) (i : IccInt N) :
    ⟪EuclideanSpace.basisFun (IccInt N) ℂ i, finVecℂ v⟫_ℂ = (v i : ℂ) := by
  rw [EuclideanSpace.basisFun_inner, finVecℂ_apply]

theorem basisFun_inner_finVecℂ {N : ℕ} (v : IccInt N → ℝ) (i : IccInt N) :
    ⟪finVecℂ v, EuclideanSpace.basisFun (IccInt N) ℂ i⟫_ℂ = (v i : ℂ) := by
  rw [← inner_conj_symm, finVecℂ_inner_basisFun, Complex.conj_ofReal]

/-- Lift a real matrix `A : Matrix (IccInt N) (IccInt N) ℝ` to a continuous `ℂ`-linear
endomorphism on `EuclideanSpace ℂ (IccInt N)`. -/
@[expose] def finMatCLM {N : ℕ} (A : Matrix (IccInt N) (IccInt N) ℝ) :
    EuclideanSpace ℂ (IccInt N) →L[ℂ] EuclideanSpace ℂ (IccInt N) :=
  (Matrix.toEuclideanLin (A.map Complex.ofReal)).toContinuousLinearMap

theorem finMatCLM_def {N : ℕ} (A : Matrix (IccInt N) (IccInt N) ℝ) :
    finMatCLM A = (Matrix.toEuclideanLin (A.map Complex.ofReal)).toContinuousLinearMap := rfl

@[simp, grind =]
theorem finMatCLM_apply {N : ℕ} (A : Matrix (IccInt N) (IccInt N) ℝ)
    (x : EuclideanSpace ℂ (IccInt N)) (i : IccInt N) :
    finMatCLM A x i = ∑ j : IccInt N, (A i j : ℂ) * x j := by
  change (Matrix.toEuclideanLin (A.map Complex.ofReal) x) i = _
  simp [Matrix.mulVec, dotProduct]

theorem finMatCLM_inner_basisFun {N : ℕ} (A : Matrix (IccInt N) (IccInt N) ℝ) (i j : IccInt N) :
    ⟪EuclideanSpace.basisFun (IccInt N) ℂ i,
      finMatCLM A (EuclideanSpace.basisFun (IccInt N) ℂ j)⟫_ℂ = (A i j : ℂ) := by
  rw [EuclideanSpace.basisFun_inner, finMatCLM_apply]
  rw [Finset.sum_eq_single j]
  · simp [EuclideanSpace.basisFun_apply]
  · intro k _ hk
    simp [EuclideanSpace.basisFun_apply, hk]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Unbounded partial-map representation of `diagOp lam` on `EuclideanSpace ℂ (IccInt N)`. -/
@[expose] def finDiagPMap {N : ℕ} (lam : IccInt N → ℝ) :
    EuclideanSpace ℂ (IccInt N) →ₗ.[ℂ] EuclideanSpace ℂ (IccInt N) :=
  (finMatCLM (diagOp lam) :
    EuclideanSpace ℂ (IccInt N) →ₗ[ℂ] EuclideanSpace ℂ (IccInt N)).toPMap ⊤

theorem finDiagPMap_def {N : ℕ} (lam : IccInt N → ℝ) :
    finDiagPMap lam =
      (finMatCLM (diagOp lam) :
        EuclideanSpace ℂ (IccInt N) →ₗ[ℂ] EuclideanSpace ℂ (IccInt N)).toPMap ⊤ := rfl

/-- Self-adjointness of `finDiagPMap lam`. -/
theorem isSelfAdjoint_finDiagPMap {N : ℕ} (lam : IccInt N → ℝ) :
    IsSelfAdjoint (finDiagPMap lam) := by
  refine LinearPMap.isSelfAdjoint_toPMap_top ?_
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  ext1 x
  change (finMatCLM (diagOp lam)).adjoint x = finMatCLM (diagOp lam) x
  have hadj : (Matrix.toEuclideanLin ((diagOp lam).map Complex.ofReal)).adjoint =
      Matrix.toEuclideanLin ((diagOp lam).map Complex.ofReal) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    congr 1
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, diagOp_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  exact congrArg (fun f ↦ f x) hadj

/-- `finDiagPMap lam` is `s`-summable (`IsResolventTraceClass`) for every `s : ℕ`. -/
theorem isResolventTraceClass_finDiagPMap {N : ℕ} (lam : IccInt N → ℝ) (s : ℕ) :
    (finDiagPMap lam).IsResolventTraceClass s :=
  isResolventTraceClass_of_orthonormalBasis (EuclideanSpace.basisFun (IccInt N) ℂ)
    (finDiagPMap lam) s

/-- Eigenbasis action of `finDiagPMap lam` on `EuclideanSpace.basisFun (IccInt N) ℂ`. -/
theorem finDiagPMap_basisFun {N : ℕ} (lam : IccInt N → ℝ) (j : IccInt N) :
    finDiagPMap lam ⟨EuclideanSpace.basisFun (IccInt N) ℂ j, trivial⟩ =
      (lam j : ℂ) • EuclideanSpace.basisFun (IccInt N) ℂ j := by
  ext i
  change (finMatCLM (diagOp lam) (EuclideanSpace.basisFun (IccInt N) ℂ j)) i = _
  rw [finMatCLM_apply, Finset.sum_eq_single j]
  · simp [EuclideanSpace.basisFun_apply]
    split_ifs with hij
    · subst hij; simp
    · simp
  · intro k _ hk
    simp [EuclideanSpace.basisFun_apply, hk]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Rank-one perturbation `R = -|D ξ⟩⟨η|` on `EuclideanSpace ℂ (IccInt N)`. -/
@[expose] def finPerturbCLM {N : ℕ} (lam ξ : IccInt N → ℝ) :
    EuclideanSpace ℂ (IccInt N) →L[ℂ] EuclideanSpace ℂ (IccInt N) :=
  -InnerProductSpace.rankOne ℂ (finVecℂ (diagOp lam *ᵥ ξ)) (finVecℂ (etaVec N))

theorem finPerturbCLM_def {N : ℕ} (lam ξ : IccInt N → ℝ) :
    finPerturbCLM lam ξ =
      -InnerProductSpace.rankOne ℂ (finVecℂ (diagOp lam *ᵥ ξ)) (finVecℂ (etaVec N)) := rfl

/-- `finPerturbCLM lam ξ` agrees with the matrix CLM of
`-rankOneMat (diagOp lam *ᵥ ξ) (etaVec N)`. -/
theorem finPerturbCLM_eq_finMatCLM {N : ℕ} (lam ξ : IccInt N → ℝ) :
    finPerturbCLM lam ξ = finMatCLM (-rankOneMat (diagOp lam *ᵥ ξ) (etaVec N)) := by
  ext x i
  simp only [finPerturbCLM_def, neg_apply, PiLp.neg_apply,
    InnerProductSpace.rankOne_apply, PiLp.smul_apply, smul_eq_mul, finVecℂ_apply,
    finMatCLM_apply, Matrix.neg_apply, rankOneMat_apply, etaVec_apply, mul_one,
    Complex.ofReal_neg, neg_mul, PiLp.inner_apply, RCLike.inner_apply,
    Complex.ofReal_one, starRingEnd_apply, star_one]
  rw [mul_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]

/-- Matrix entries `R_{ij} = -(D ξ)_i` of `finPerturbCLM lam ξ` in `EuclideanSpace.basisFun`. -/
theorem finPerturbCLM_inner_basisFun {N : ℕ} (lam ξ : IccInt N → ℝ) (i j : IccInt N) :
    ⟪EuclideanSpace.basisFun (IccInt N) ℂ i,
      finPerturbCLM lam ξ (EuclideanSpace.basisFun (IccInt N) ℂ j)⟫_ℂ =
      -((diagOp lam *ᵥ ξ) i : ℂ) := by
  rw [finPerturbCLM_eq_finMatCLM, finMatCLM_inner_basisFun]
  simp

/-- General Section 7 derivative identities (lines 1480–1483): for an orthonormal eigenbasis `b`
with injective spectrum `lam` and `f'(λ_j) = β_j`, `f''(λ_j) = α_j`,
`d/dt tr f(D + t R)|_{t=0} = ∑ j, R_{jj} β_j` and
`d²/dt² tr f(D + t R)|_{t=0} = ∑ i, ∑ j, R_{ij} R_{ji} q_{ij}`. -/
theorem sa_first_second_deriv_eq_sum_Q {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype ι] {s : ℕ} {f fHat : ℝ → ℂ} {C : ℝ}
    (hf : LinearPMap.IsArakiSmoothClass s f fHat C) (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) (b : OrthonormalBasis ι ℂ H) (lam alpha beta : ι → ℝ)
    (hlam_inj : Function.Injective lam)
    (hb_dom : ∀ i, b i ∈ D.domain) (hb_eig : ∀ i, D ⟨b i, hb_dom i⟩ = (lam i : ℂ) • b i)
    (hf1 : ∀ j, deriv f (lam j) = (beta j : ℂ))
    (hf2 : ∀ j, iteratedDeriv 2 f (lam j) = (alpha j : ℂ)) :
    deriv (fun t : ℝ ↦ (D.arakiFuncCalc hD R fHat t).operatorTrace) 0 =
        ∑ j : ι, ⟪b j, R (b j)⟫_ℂ * (beta j : ℂ) ∧
      iteratedDeriv 2 (fun t : ℝ ↦ (D.arakiFuncCalc hD R fHat t).operatorTrace) 0 =
        ∑ i : ι, ∑ j : ι, ⟪b i, R (b j)⟫_ℂ * ⟪b j, R (b i)⟫_ℂ *
          (@ite ℂ (i = j) (Classical.propDecidable _) (alpha i : ℂ)
            (((beta i - beta j) / (lam i - lam j) : ℝ) : ℂ)) := by
  classical
  have hDs := isResolventTraceClass_of_orthonormalBasis b D s
  refine ⟨?_, ?_⟩
  · have hfirst := lem_sa_first hf D hD hDs R b.toHilbertBasis lam
      (fun i ↦ by simpa using hb_dom i) (fun i ↦ by simpa using hb_eig i)
    rw [hfirst, tsum_fintype]
    simp only [OrthonormalBasis.coe_toHilbertBasis]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hf1 j]
  · have hsecond := lem_sa_second hf D hD hDs R b.toHilbertBasis lam
      (fun i ↦ by simpa using hb_dom i) (fun i ↦ by simpa using hb_eig i)
    rw [hsecond, tsum_fintype]
    simp_rw [tsum_fintype, OrthonormalBasis.coe_toHilbertBasis]
    have hsplit : (2 : ℂ) * ∑ i : ι, ∑ j : ι,
          ⟪b i, R (b j)⟫_ℂ * ⟪b j, R (b i)⟫_ℂ *
            Lagrange.hermiteGenocchi 2 f ![lam i, lam j, lam i] =
        ∑ i : ι, ∑ j : ι, ⟪b i, R (b j)⟫_ℂ * ⟪b j, R (b i)⟫_ℂ *
          (Lagrange.hermiteGenocchi 2 f ![lam i, lam j, lam i] +
            Lagrange.hermiteGenocchi 2 f ![lam j, lam i, lam j]) := by
      have hswap : (∑ i : ι, ∑ j : ι, ⟪b i, R (b j)⟫_ℂ * ⟪b j, R (b i)⟫_ℂ *
            Lagrange.hermiteGenocchi 2 f ![lam j, lam i, lam j]) =
          ∑ i : ι, ∑ j : ι, ⟪b i, R (b j)⟫_ℂ * ⟪b j, R (b i)⟫_ℂ *
            Lagrange.hermiteGenocchi 2 f ![lam i, lam j, lam i] := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_comm ⟪b i, R (b j)⟫_ℂ ⟪b j, R (b i)⟫_ℂ]
      have hadd := congrArg (fun x ↦ (∑ i : ι, ∑ j : ι, ⟪b i, R (b j)⟫_ℂ * ⟪b j, R (b i)⟫_ℂ *
          Lagrange.hermiteGenocchi 2 f ![lam i, lam j, lam i]) + x) hswap
      rw [← two_mul] at hadd
      rw [← hadd, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit]
    have hf_c2 : ContDiff ℝ 2 f := hf.contDiff.of_le (by simp)
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [hermiteGenocchi_two_symm hf_c2 (lam i) (lam j)]
    by_cases hij : i = j
    · subst hij; simp [hf2 i]
    · have hne : lam i ≠ lam j := hlam_inj.ne hij
      simp only [hij, hne, ↓reduceIte, hf1 i, hf1 j]
      push_cast; rfl

/-- **Proposition 7.5** (Section 7, lines 1490–1509):
In finite dimension (`EuclideanSpace ℂ (IccInt N)`), under `Q = specActionMatrix lam a b ≥ 0`,
`Q *ᵥ ξ = 0`, `γ *ᵥ ξ = ξ`, `⟨ξ, η⟩ = 1`, injective `lam`, antisymmetric `b`, and
`R = -|D ξ⟩⟨η|`, for any `f ∈ ℰ^s` with `f'(lam j) = b j` and `f''(lam j) = a j`:
* `d/dt tr f(D + t R)|_{t=0} = ⟨D ξ, Q (D ξ)⟩ ≥ 0`,
* `d²/dt² tr f(D + t R)|_{t=0} = ∑ i j, R_{ij} R_{ji} q_{ij} = ⟨D ξ, Q (D ξ)⟩ ≥ 0`.
(Note: Section 4.3 line 1143 has a spurious `1/2` factor whereas Section 7 line 1482 and
Proposition 7.5 have the exact factor `1` formalized here.) -/
theorem prop_der_sa {N : ℕ} {lam a b ξ : IccInt N → ℝ}
    (hlam_inj : Function.Injective lam) (hb : ∀ i, b (negIccInt i) = -b i)
    (hQ_psd : (specActionMatrix lam a b).PosSemidef)
    (hξ_ker : specActionMatrix lam a b *ᵥ ξ = 0)
    (hξ_even : gradingMap N *ᵥ ξ = ξ) (hξη : dotProduct ξ (etaVec N) = 1)
    {s : ℕ} {f fHat : ℝ → ℂ} {C : ℝ}
    (hf : LinearPMap.IsArakiSmoothClass s f fHat C)
    (hf1 : ∀ j, deriv f (lam j) = (b j : ℂ))
    (hf2 : ∀ j, iteratedDeriv 2 f (lam j) = (a j : ℂ)) :
    let D_op := finDiagPMap lam
    let hD := isSelfAdjoint_finDiagPMap lam
    let R := finPerturbCLM lam ξ
    let Q := specActionMatrix lam a b
    let e := EuclideanSpace.basisFun (IccInt N) ℂ
    deriv (fun t : ℝ ↦ (D_op.arakiFuncCalc hD R fHat t).operatorTrace) 0 =
        ((dotProduct (diagOp lam *ᵥ ξ) (Q *ᵥ (diagOp lam *ᵥ ξ)) : ℝ) : ℂ) ∧
      iteratedDeriv 2 (fun t : ℝ ↦ (D_op.arakiFuncCalc hD R fHat t).operatorTrace) 0 =
        ∑ i : IccInt N, ∑ j : IccInt N, ⟪e i, R (e j)⟫_ℂ * ⟪e j, R (e i)⟫_ℂ * (Q i j : ℂ) ∧
      iteratedDeriv 2 (fun t : ℝ ↦ (D_op.arakiFuncCalc hD R fHat t).operatorTrace) 0 =
        ((dotProduct (diagOp lam *ᵥ ξ) (Q *ᵥ (diagOp lam *ᵥ ξ)) : ℝ) : ℂ) ∧
      0 ≤ dotProduct (diagOp lam *ᵥ ξ) (Q *ᵥ (diagOp lam *ᵥ ξ)) := by
  intro D_op hD R Q e
  obtain ⟨hfirst, hsecond⟩ := sa_first_second_deriv_eq_sum_Q hf D_op hD R e lam a b hlam_inj
    (fun _ ↦ trivial) (fun j ↦ finDiagPMap_basisFun lam j) hf1 hf2
  have hQξ : Q *ᵥ (diagOp lam *ᵥ ξ) = -betaVec b :=
    keyGeneral_mulVec_diag hlam_inj hb hξ_ker hξ_even hξη
  have hR_entry (i j : IccInt N) : ⟪e i, R (e j)⟫_ℂ = -((diagOp lam *ᵥ ξ) i : ℂ) :=
    finPerturbCLM_inner_basisFun lam ξ i j
  have h1_eq : deriv (fun t : ℝ ↦ (D_op.arakiFuncCalc hD R fHat t).operatorTrace) 0 =
      ((dotProduct (diagOp lam *ᵥ ξ) (Q *ᵥ (diagOp lam *ᵥ ξ)) : ℝ) : ℂ) := by
    rw [hfirst]
    simp_rw [hR_entry]
    have hdot : dotProduct (diagOp lam *ᵥ ξ) (Q *ᵥ (diagOp lam *ᵥ ξ)) =
        ∑ j : IccInt N, -((diagOp lam *ᵥ ξ) j) * b j := by
      rw [hQξ, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Pi.neg_apply, betaVec_apply]; ring
    rw [hdot, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  have h2_sum : iteratedDeriv 2 (fun t : ℝ ↦ (D_op.arakiFuncCalc hD R fHat t).operatorTrace) 0 =
      ∑ i : IccInt N, ∑ j : IccInt N, ⟪e i, R (e j)⟫_ℂ * ⟪e j, R (e i)⟫_ℂ * (Q i j : ℂ) := by
    rw [hsecond]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    dsimp only [Q]
    rw [specActionMatrix_apply]
    by_cases hij : i = j <;> simp [hij]
  have h2_quad : iteratedDeriv 2 (fun t : ℝ ↦ (D_op.arakiFuncCalc hD R fHat t).operatorTrace) 0 =
      ((dotProduct (diagOp lam *ᵥ ξ) (Q *ᵥ (diagOp lam *ᵥ ξ)) : ℝ) : ℂ) := by
    rw [h2_sum]
    simp_rw [hR_entry]
    set v : IccInt N → ℝ := diagOp lam *ᵥ ξ
    rw [dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (Q *ᵥ v) i = ∑ j : IccInt N, Q i j * v j from rfl,
      Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast; ring
  have hnn : 0 ≤ dotProduct (diagOp lam *ᵥ ξ) (Q *ᵥ (diagOp lam *ᵥ ξ)) := by
    simpa [star_trivial] using hQ_psd.dotProduct_mulVec_nonneg (diagOp lam *ᵥ ξ)
  exact ⟨h1_eq, h2_sum, h2_quad, hnn⟩

end PropDerSA

end Papers.arxiv_2511_23257

end
