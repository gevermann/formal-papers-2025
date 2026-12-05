module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, "Improvement of
   Sinc-collocation methods for Volterra-Fredholm integral equations of the second kind and
   their theoretical analysis", arXiv:2503.11569 (v3), https://arxiv.org/abs/2503.11569v3, DOI:
   https://doi.org/10.1016/j.cam.2025.117055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11569.DiscreteOps
public import Papers.arxiv_2503_11569.Regularity
public import Papers.arxiv_2503_11569.SincApproxErrors
public import Papers.arxiv_2503_11569.SincQuadIndefErrors

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convergence Analysis of the Improved SE-Sinc Collocation Method

This module formalizes the single-exponential (`SE`) Sinc-collocation convergence theory of
Okayama (`arXiv:2503.11569v3`), covering the Brakhage–Atkinson perturbation theorem on
`C(Set.Icc a b, ℂ)`, operator-norm convergence of all four SE-Nyström product terms, the
SE-Nyström error estimate, the equivalence between the Nyström equation, the projected collocation
equation, and the finite-dimensional linear system, and the main $O(\sqrt{N} e^{-\sqrt{\pi d
\alpha N}})$ convergence theorem.

## Main declarations

* `Papers.arxiv_2503_11569.atkinsonPerturbationIcc`: Brakhage–Atkinson perturbation theorem on
  `C(Set.Icc a b, ℂ)`.
* `Papers.arxiv_2503_11569.norm_complexIndefBasis_le_openStrip`: uniform strip growth bound
  for `Sinc.complexIndefBasis`.
* `Papers.arxiv_2503_11569.opNorm_seNystrom_comp_le`,
  `Papers.arxiv_2503_11569.tendsto_opNorm_seNystrom_comp`: explicit decay and operator-norm
  convergence `‖(X - X_N) ∘ X_N‖ → 0` for all four Volterra–Fredholm composition terms.
* `Papers.arxiv_2503_11569.seNystrom_error_le`: eventual unique solvability and
  $O(e^{-\sqrt{\pi d \alpha N}})$ error bound for the SE-Nyström equation.
* `Papers.arxiv_2503_11569.seCollocation_system_equiv`,
  `Papers.arxiv_2503_11569.seNystrom_collocation_equiv`: equivalences between the SE-Nyström
  equation, the projected SE-collocation equation, and the linear system with `vSEApprox`.
* `Papers.arxiv_2503_11569.seSincCollocation_convergence`: main SE-Sinc collocation
  convergence theorem on `C(Set.Icc a b, ℂ)`.

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`):
* Section 6.3, Theorem 6.6 (`\label{thm:Atkinson}`, lines 1363–1395): `atkinsonPerturbationIcc`.
* Section 6.3, display `\label{eq:bound-J}` (line 1491) and Lemma 6.7
  (`\label{lem:operator-norm-converge}`, lines 1416–1519): `norm_complexIndefBasis_le_openStrip`,
  `opNorm_seNystrom_comp_le`, `tendsto_opNorm_seNystrom_comp`.
* Section 6.3, Theorem 6.8 (`\label{thm:error-SE-Nystroem}`, lines 1524–1589):
  `seNystrom_error_le`.
* Section 6.4, Proposition 6.9 (`\label{prop:SE-collocation-system}`, lines 1598–1603) and
  Proposition 6.10 (`\label{prop:SE-Nystroem-collocation}`, lines 1607–1659):
  `seCollocation_system_equiv`, `seNystrom_collocation_equiv`.
* Section 4.1, Theorem 4.1 (`\label{thm:SE-Sinc-collocation}`, lines 972–995) and Sections 6.1
  and 6.4 (lines 1196–1255, 1661–1686): `seSincCollocation_convergence`.

-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2503_11569

/-! ### 1. Brakhage–Atkinson Perturbation Theorem on `C(Set.Icc a b, ℂ)` -/

/-- Brakhage–Atkinson perturbation theorem on `C(Set.Icc a b, ℂ)`: if `I - X` is a continuous
linear equivalence `e`, `Xn` is compact, and `‖(X - Xn) ∘ Xn‖ < 1 / ‖e⁻¹‖`, then `I - Xn` is a
continuous linear equivalence `eN` satisfying the explicit inverse-norm bound, unique solvability
of `w - Xn w = g`, and the error bound `‖u - w‖ ≤ ‖eN⁻¹‖ * ‖(X - Xn) u‖`. -/
theorem atkinsonPerturbationIcc {a b : ℝ} (hab : a < b)
    {X Xn : C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ)}
    (e : C(Set.Icc a b, ℂ) ≃L[ℂ] C(Set.Icc a b, ℂ))
    (he : e.toContinuousLinearMap = ContinuousLinearMap.id ℂ C(Set.Icc a b, ℂ) - X)
    (hXn : IsCompactOperator Xn)
    (hsmall : ‖(X - Xn).comp Xn‖ < 1 / ‖e.symm.toContinuousLinearMap‖) :
    ∃ eN : C(Set.Icc a b, ℂ) ≃L[ℂ] C(Set.Icc a b, ℂ),
      eN.toContinuousLinearMap = ContinuousLinearMap.id ℂ C(Set.Icc a b, ℂ) - Xn ∧
      ‖eN.symm.toContinuousLinearMap‖ ≤
        (1 + ‖e.symm.toContinuousLinearMap‖ * ‖Xn‖) /
          (1 - ‖e.symm.toContinuousLinearMap‖ * ‖(X - Xn).comp Xn‖) ∧
      (∀ g : C(Set.Icc a b, ℂ), ∃! w : C(Set.Icc a b, ℂ), w - Xn w = g) ∧
      (∀ g u w : C(Set.Icc a b, ℂ), u - X u = g → w - Xn w = g →
        ‖u - w‖ ≤ ‖eN.symm.toContinuousLinearMap‖ * ‖(X - Xn) u‖) := by
  have hsymm_pos : 0 < ‖e.symm.toContinuousLinearMap‖ := by
    let c₁ : C(Set.Icc a b, ℂ) := ContinuousMap.const (Set.Icc a b) (1 : ℂ)
    have hc₁_ge : (1 : ℝ) ≤ ‖c₁‖ := by
      simpa [c₁] using ContinuousMap.norm_coe_le_norm c₁ ⟨a, le_rfl, hab.le⟩
    have hle : ‖c₁‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e c₁‖ := by
      simpa using e.symm.toContinuousLinearMap.le_opNorm (e c₁)
    by_contra hle0
    have h0 : ‖e.symm.toContinuousLinearMap‖ = 0 := le_antisymm (not_lt.mp hle0) (norm_nonneg _)
    rw [h0, zero_mul] at hle; linarith
  have hprod : ‖e.symm.toContinuousLinearMap‖ * ‖(X - Xn).comp Xn‖ < 1 := by
    rw [mul_comm]; exact (lt_div_iff₀ hsymm_pos).mp hsmall
  refine ⟨ContinuousLinearMap.atkinsonPerturbationCLE e he hXn hprod,
    ContinuousLinearMap.atkinsonPerturbationCLE_toContinuousLinearMap e he hXn hprod,
    ContinuousLinearMap.opNorm_atkinsonPerturbationCLE_symm_le e he hXn hprod,
    fun g ↦ ContinuousLinearMap.existsUnique_sub_eq_of_atkinsonPerturbation e he hXn hprod g,
    fun g u w hu hw ↦
      ContinuousLinearMap.norm_sub_le_of_atkinsonPerturbation e he hXn hprod hu hw⟩

/-! ### 2. Strip Growth of `Sinc.complexIndefBasis` and SE Strip Error Helpers -/

private lemma integral_cosh_mul_eq_sinh_div {u : ℝ} (hu : u ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.cosh (u * t) = Real.sinh u / u := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.sinh (u * s) / u) (Real.cosh (u * t)) t := fun t _ ↦ by
    have h1 := (Real.hasDerivAt_sinh (u * t)).comp t ((hasDerivAt_id t).const_mul u)
    simpa [mul_div_cancel_right₀ _ hu] using h1.div_const u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  simp [Real.sinh_zero]

private lemma one_le_sinh_div {u : ℝ} (hu : 0 < u) : 1 ≤ Real.sinh u / u := by
  rw [← integral_cosh_mul_eq_sinh_div hu.ne']
  calc (1 : ℝ) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by simp
    _ ≤ ∫ t in (0 : ℝ)..1, Real.cosh (u * t) :=
      intervalIntegral.integral_mono_on zero_le_one
        (continuous_const.intervalIntegrable (μ := volume) 0 1)
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
        fun t _ ↦ Real.one_le_cosh (u * t)

private lemma sinh_div_le_sinh_div {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    Real.sinh u / u ≤ Real.sinh v / v := by
  have hv : 0 < v := hu.trans_le huv
  rw [← integral_cosh_mul_eq_sinh_div hu.ne', ← integral_cosh_mul_eq_sinh_div hv.ne']
  refine intervalIntegral.integral_mono_on zero_le_one
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
    fun t ht ↦ Real.cosh_le_cosh.mpr ?_
  rw [abs_of_nonneg (mul_nonneg hu.le ht.1), abs_of_nonneg (mul_nonneg hv.le ht.1)]
  exact mul_le_mul_of_nonneg_right huv ht.1

private lemma sinh_mul_exp_neg_le_half (u : ℝ) : Real.sinh u * Real.exp (-u) ≤ 1 / 2 := by
  have h : Real.sinh u * Real.exp (-u) = (1 - Real.exp (-(2 * u))) / 2 := by
    rw [Real.sinh_eq, div_mul_eq_mul_div, sub_mul, ← Real.exp_add, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, show -u + -u = -(2 * u) by ring]
  rw [h]; linarith [Real.exp_pos (-(2 * u))]

/-- Uniform growth bound for `Sinc.complexIndefBasis` on `Quadrature.openStrip d`:
`‖Sinc.complexIndefBasis j h ζ‖ ≤ (5 * h ^ 2 / (π ^ 2 * d)) * sinh (π * d / h)`. -/
theorem norm_complexIndefBasis_le_openStrip {d h : ℝ} (hd0 : 0 < d) (hh : 0 < h) (j : ℤ)
    {ζ : ℂ} (hζ : ζ ∈ Quadrature.openStrip d) :
    ‖Sinc.complexIndefBasis j h ζ‖ ≤
      (5 * h ^ 2 / (Real.pi ^ 2 * d)) * Real.sinh (Real.pi * d / h) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrew : (5 * h / Real.pi) * (Real.sinh (Real.pi * d / h) / (Real.pi * d / h)) =
      (5 * h ^ 2 / (Real.pi ^ 2 * d)) * Real.sinh (Real.pi * d / h) := by
    field_simp [hpi.ne', hd0.ne', hh.ne']
  rw [← hrew]
  by_cases him : ζ.im = 0
  · have hζeq : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hζeq, Sinc.complexIndefBasis_ofReal, Complex.norm_real, Real.norm_eq_abs]
    have h11 : (11 / 10 : ℝ) ≤ 5 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) hpi]; linarith [Real.pi_lt_d2]
    calc |Sinc.indefBasis j h ζ.re|
        ≤ (11 / 10) * h := Sinc.abs_indefBasis_le hh.le j ζ.re
      _ ≤ (5 / Real.pi) * h := mul_le_mul_of_nonneg_right h11 hh.le
      _ = (5 * h / Real.pi) * 1 := by ring
      _ ≤ (5 * h / Real.pi) * (Real.sinh (Real.pi * d / h) / (Real.pi * d / h)) :=
          mul_le_mul_of_nonneg_left (one_le_sinh_div (by positivity)) (by positivity)
  · have hbd := Sinc.norm_complexIndefBasis_add_mul_I_le hh him j ζ.re
    rw [Complex.re_add_im ζ] at hbd
    have him_lt : |ζ.im| < d := by simpa [Quadrature.mem_openStrip_iff] using hζ
    have hu_pos : 0 < Real.pi * |ζ.im| / h := by positivity [abs_pos.mpr him]
    have huv : Real.pi * |ζ.im| / h ≤ Real.pi * d / h :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left him_lt.le hpi.le) hh.le
    exact hbd.trans (mul_le_mul_of_nonneg_left (sinh_div_le_sinh_div hu_pos huv) (by positivity))

private lemma seStepSize_le_sqrt {α d : ℝ} (hα0 : 0 < α) (hd0 : 0 < d) {N : ℕ} (hN : 1 ≤ N) :
    seStepSize d α N ≤ Real.sqrt (Real.pi * d / α) := by
  rw [seStepSize_def]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (le_mul_of_one_le_right hα0.le (by exact_mod_cast hN)))

private lemma seDeriv_step_sum_le_uniform {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α) (hd0 : 0 < d)
    {N : ℕ} (hN : 1 ≤ N) {h : ℝ} (hh : 0 < h) (hheq : h = seStepSize d α N) :
    h * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Sinc.seDeriv a b ((j : ℝ) * h) ≤
      (b - a) + Real.sqrt (Real.pi * d / α) * (b - a) / 4 := by
  refine (Sinc.seDeriv_step_sum_le hab hh N).trans ?_
  have hh_le := hheq ▸ seStepSize_le_sqrt hα0 hd0 hN
  have := sub_pos.mpr hab; gcongr

private lemma differentiableOn_seComplexDeriv {a b d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi) :
    DifferentiableOn ℂ (Sinc.seComplexDeriv a b) (Quadrature.openStrip d) := by
  rw [funext (Sinc.seComplexDeriv_def a b)]
  refine DifferentiableOn.div (differentiableOn_const _)
    ((by fun_prop : Differentiable ℂ fun ζ ↦
      (4 : ℂ) * Complex.cosh (ζ / 2) ^ 2).differentiableOn)
    fun ζ hζ ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2
      (Sinc.cosh_half_ne_zero hd0 hdπ (Quadrature.openStrip_subset_closedStrip d hζ)))

private lemma seStrip_quad_and_indef_err_le {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hd0 : 0 < d) :
    ∃ C > 0, ∀ {f Φ : ℂ → ℂ} {K : ℝ}, 0 ≤ K →
      ContinuousOn (fun s : ℝ ↦ f (s : ℂ)) (Set.Icc a b) →
      DifferentiableOn ℂ Φ (Quadrature.openStrip d) →
      (∀ ζ ∈ Quadrature.openStrip d, ‖Φ ζ‖ ≤ K * Real.exp (-|ζ.re|)) →
      (∀ x : ℝ, f (Sinc.seReal a b x : ℂ) * (Sinc.seDeriv a b x : ℂ) = Φ (x : ℂ)) →
      ∀ N : ℕ, 1 ≤ N →
        let h := seStepSize d α N
        ∀ hh : 0 < h,
          ‖(∫ s in a..b, f (s : ℂ)) -
              (h : ℂ) * ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
                f (Sinc.seReal a b (j * h) : ℂ) * (Sinc.seDeriv a b (j * h) : ℂ)‖ ≤
            C * K * Real.exp (-Real.pi * d / h) ∧
          ∀ t : Set.Icc a b,
            ‖(∫ s in a..(t : ℝ), f (s : ℂ)) -
                ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
                  f (Sinc.seReal a b (j * h) : ℂ) * (Sinc.seDeriv a b (j * h) : ℂ) *
                    Sinc.pulledIndefSincC ℂ hab (Sinc.continuous_seReal a b)
                      (Sinc.seReal_mem_Ioo hab) (fun _ ht ↦ Sinc.seReal_seInv hab ht)
                      (Sinc.seInv_seReal hab) (Sinc.tendsto_seInv_nhdsGT hab)
                      (Sinc.tendsto_seInv_nhdsLT hab) j hh t‖ ≤
              C * K * Real.exp (-Real.pi * d / h) := by
  have hsinh0 : 0 < Real.sinh (Real.sqrt (Real.pi * d * α)) :=
    Real.sinh_pos_iff.mpr (Real.sqrt_pos.mpr (by positivity))
  set C_q : ℝ := 2 / Real.sinh (Real.sqrt (Real.pi * d * α)) + 2
  set C_i : ℝ := 12 * Real.sqrt (Real.pi * d / α) / (Real.pi ^ 2 * d) + 22 / 10
  set C : ℝ := max C_q C_i
  refine ⟨C, lt_of_lt_of_le (by positivity : 0 < C_q) (le_max_left _ _),
    fun {f Φ K} hK hf_cont hΦ_diff hΦ_bd hpull N hN hh ↦ ?_⟩
  set h := seStepSize d α N
  obtain ⟨hπdh, hαNh, _⟩ := seStepIds hd0 hα0 hN
  have hh_le : h ≤ Real.sqrt (Real.pi * d / α) := seStepSize_le_sqrt hα0 hd0 hN
  have hNh_ge : Real.pi * d / h ≤ (N : ℝ) * h := by
    calc Real.pi * d / h = α * ((N : ℝ) * h) := by rw [hπdh, ← hαNh]; ring
      _ ≤ 1 * ((N : ℝ) * h) := mul_le_mul_of_nonneg_right hα1 (by positivity)
      _ = (N : ℝ) * h := one_mul _
  have hexp_Nh : Real.exp (-(1 : ℝ) * N * h) ≤ Real.exp (-Real.pi * d / h) :=
    Real.exp_le_exp.mpr (by rw [show -Real.pi * d / h = -(Real.pi * d / h) by ring]; linarith)
  have hΦ_neg : ∀ ζ ∈ Quadrature.openStrip d, ζ.re ≤ 0 →
      ‖Φ ζ‖ ≤ K * Real.exp ((1 : ℝ) * ζ.re) := fun ζ hζ hre ↦ by
    simpa [abs_of_nonpos hre] using hΦ_bd ζ hζ
  have hΦ_pos : ∀ ζ ∈ Quadrature.openStrip d, 0 ≤ ζ.re →
      ‖Φ ζ‖ ≤ K * Real.exp (-(1 : ℝ) * ζ.re) := fun ζ hζ hre ↦ by
    simpa [abs_of_nonneg hre] using hΦ_bd ζ hζ
  have hM : ∀ y ∈ Set.Ioo 0 d, Quadrature.stripBoundaryL1 Φ y ≤ 4 * K := fun y hy ↦
    ((Sinc.hasBiExpStripDecay_of_openStrip hΦ_diff hΦ_neg hΦ_pos hy.2).stripBoundaryL1_le
      hy.1.le zero_lt_one zero_lt_one).trans_eq (by ring)
  have hpull_fun : (fun x : ℝ ↦ f (Sinc.seReal a b x : ℂ) * (Sinc.seDeriv a b x : ℂ)) =
      fun x : ℝ ↦ Φ (x : ℂ) := funext hpull
  have hpull_int :
      Integrable (fun x : ℝ ↦ f (Sinc.seReal a b x : ℂ) * (Sinc.seDeriv a b x : ℂ)) := by
    rw [hpull_fun]
    exact integrable_of_norm_le_exp_abs zero_lt_one
      (hΦ_diff.continuousOn.comp_continuous Complex.continuous_ofReal fun x ↦ by
        simpa [Quadrature.mem_openStrip_iff] using hd0)
      fun x ↦ by simpa using hΦ_bd (x : ℂ) (by simpa [Quadrature.mem_openStrip_iff] using hd0)
  have hpb := pullback_intervalIntegrals_eq hab (Sinc.hasDerivAt_seReal a b)
    (continuous_seDeriv a b) (Sinc.seReal_mem_Ioo hab) (fun _ ht ↦ Sinc.seReal_seInv hab ht)
    (Sinc.tendsto_seReal_atBot a b) (Sinc.tendsto_seReal_atTop a b)
    (hf_cont.mono Set.Ioo_subset_Icc_self)
    ((hf_cont.mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable) hpull_int
  have hquad_bd : ‖(∫ s in a..b, f (s : ℂ)) -
      (h : ℂ) * ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        f (Sinc.seReal a b (j * h) : ℂ) * (Sinc.seDeriv a b (j * h) : ℂ)‖ ≤
      C * K * Real.exp (-Real.pi * d / h) := by
    have hq := Sinc.norm_integral_sub_sincQuadTruncComplex_openStrip_le
      hd0 zero_lt_one zero_lt_one hK hh hΦ_diff hΦ_neg hΦ_pos hM N N
    have hsum_eq : Quadrature.sincQuadTruncComplex Φ h N N =
        (h : ℂ) * ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          f (Sinc.seReal a b (j * h) : ℂ) * (Sinc.seDeriv a b (j * h) : ℂ) := by
      rw [Quadrature.sincQuadTruncComplex_def]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (j : ℂ) * (h : ℂ) = (((j : ℝ) * h : ℝ) : ℂ) by push_cast; rfl, ← hpull]
    rw [hpb.1, hpull_fun, ← hsum_eq]
    have hsinh_ge : Real.sinh (Real.sqrt (Real.pi * d * α)) ≤ Real.sinh (Real.pi * d / h) := by
      rw [hπdh]
      exact Real.sinh_strictMono.monotone (Real.sqrt_le_sqrt
        (le_mul_of_one_le_right (by positivity) (show (1 : ℝ) ≤ N by exact_mod_cast hN)))
    have hdiv_le : Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h)) ≤
        Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.sqrt (Real.pi * d * α))) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
        (mul_le_mul_of_nonneg_left hsinh_ge zero_le_two)
    refine hq.trans ?_
    calc (Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h))) * (4 * K) +
            (K / 1) * Real.exp (-1 * N * h) + (K / 1) * Real.exp (-1 * N * h)
        ≤ (Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.sqrt (Real.pi * d * α)))) * (4 * K) +
            K * Real.exp (-Real.pi * d / h) + K * Real.exp (-Real.pi * d / h) := by
          rw [div_one]
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hdiv_le (by positivity))
            (mul_le_mul_of_nonneg_left hexp_Nh hK)) (mul_le_mul_of_nonneg_left hexp_Nh hK)
      _ = C_q * K * Real.exp (-Real.pi * d / h) := by dsimp [C_q]; ring
      _ ≤ C * K * Real.exp (-Real.pi * d / h) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hK)
            (Real.exp_pos _).le
  refine ⟨hquad_bd, fun ⟨t, ht⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hta
  · have hnn : 0 ≤ C * K * Real.exp (-Real.pi * d / h) := by positivity
    simpa [Sinc.pulledIndefSincC_apply_left] using hnn
  rcases eq_or_lt_of_le ht.2 with htb_eq | htb
  · have hp_val : ∀ j : ℤ, Sinc.pulledIndefSincC ℂ hab (Sinc.continuous_seReal a b)
        (Sinc.seReal_mem_Ioo hab) (fun _ ht' ↦ Sinc.seReal_seInv hab ht')
        (Sinc.seInv_seReal hab) (Sinc.tendsto_seInv_nhdsGT hab)
        (Sinc.tendsto_seInv_nhdsLT hab) j hh ⟨t, ht⟩ = (h : ℂ) := fun j ↦ by
      have hsub : (⟨t, ht⟩ : Set.Icc a b) = ⟨b, hab.le, le_rfl⟩ := Subtype.ext htb_eq
      rw [hsub]; exact Sinc.pulledIndefSincC_apply_right ..
    simp_rw [hp_val]; rw [htb_eq]
    have hsum_rew : ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        f (Sinc.seReal a b (j * h) : ℂ) * (Sinc.seDeriv a b (j * h) : ℂ) * (h : ℂ) =
        (h : ℂ) * ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          f (Sinc.seReal a b (j * h) : ℂ) * (Sinc.seDeriv a b (j * h) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_rew]; exact hquad_bd
  have hind := Sinc.norm_integral_Iic_sub_sum_sinc_indef_openStrip_le
    hd0 zero_lt_one zero_lt_one hK hh hΦ_diff hΦ_neg hΦ_pos hM N (Sinc.seInv a b t)
  have hsum_rew : ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      f (Sinc.seReal a b (j * h) : ℂ) * (Sinc.seDeriv a b (j * h) : ℂ) *
        Sinc.pulledIndefSincC ℂ hab (Sinc.continuous_seReal a b) (Sinc.seReal_mem_Ioo hab)
          (fun _ ht' ↦ Sinc.seReal_seInv hab ht') (Sinc.seInv_seReal hab)
          (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) j hh ⟨t, ht⟩ =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        Φ ((j : ℂ) * (h : ℂ)) * (Sinc.indefBasis j h (Sinc.seInv a b t) : ℂ) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Sinc.pulledIndefSincC_apply_Ioo _ _ _ _ _ _ _ _ _ _ ⟨hta, htb⟩,
        show (j : ℂ) * (h : ℂ) = (((j : ℝ) * h : ℝ) : ℂ) by push_cast; rfl, ← hpull]; rfl
  rw [hpb.2 t ⟨hta, htb⟩, hpull_fun, hsum_rew]
  refine hind.trans ?_
  have ht1 : (3 * h * Real.exp (-Real.pi * d / h) / (Real.pi ^ 2 * d)) * (4 * K) ≤
      (12 * Real.sqrt (Real.pi * d / α) / (Real.pi ^ 2 * d)) * K *
        Real.exp (-Real.pi * d / h) := by
    have hm : 3 * h ≤ 3 * Real.sqrt (Real.pi * d / α) :=
      mul_le_mul_of_nonneg_left hh_le (by norm_num)
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le) (by positivity : 0 ≤ Real.pi ^ 2 * d))
      (by positivity : 0 ≤ 4 * K)).trans_eq (by ring)
  have ht2 : (11 / 10 : ℝ) * K *
      (Real.exp (-1 * N * h) / 1 + Real.exp (-1 * N * h) / 1) ≤
      (22 / 10 : ℝ) * K * Real.exp (-Real.pi * d / h) := by
    rw [div_one]
    exact (mul_le_mul_of_nonneg_left (show Real.exp (-1 * N * h) + Real.exp (-1 * N * h) ≤
      2 * Real.exp (-Real.pi * d / h) by linarith) (by positivity)).trans_eq (by ring)
  calc _ ≤ (12 * Real.sqrt (Real.pi * d / α) / (Real.pi ^ 2 * d)) * K *
              Real.exp (-Real.pi * d / h) +
            (22 / 10 : ℝ) * K * Real.exp (-Real.pi * d / h) := add_le_add ht1 ht2
    _ = C_i * K * Real.exp (-Real.pi * d / h) := by dsimp [C_i]; ring
    _ ≤ C * K * Real.exp (-Real.pi * d / h) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hK)
          (Real.exp_pos _).le

private lemma seKernelHC_err_le {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hd0 : 0 < d) (hdπ : d < Real.pi) :
    let hD := isAdmissibleStripImageDomain_seDomain hab hd0 hdπ
    ∃ C > 0, ∀ {kL : ℂ → ℂ → ℂ} (hkL : IsUniformKernelHC (Sinc.seDomain a b d) kL)
      {KL : ℝ}, 0 ≤ KL →
      (∀ z ∈ closure (Sinc.seDomain a b d), ∀ w ∈ closure (Sinc.seDomain a b d), ‖kL z w‖ ≤ KL) →
      ∀ {u : ℂ → ℂ} (hu : IsMemHC (Sinc.seDomain a b d) u) {M : ℝ}, 0 ≤ M →
      (∀ z ∈ closure (Sinc.seDomain a b d), ‖u z‖ ≤ M) →
      ∀ N : ℕ, 1 ≤ N →
        let h := seStepSize d α N
        ∀ hh : 0 < h,
          let hkL_icc := hkL.continuousOn_Icc_prod hD
          let u_icc := restrictClosedDomainToIcc hD hu
          ‖(volterraOpIcc a b hab.le kL hkL_icc - volterraSECLM hab kL hkL_icc N hh) u_icc‖ ≤
            C * KL * M * Real.exp (-Real.sqrt (Real.pi * d * α * N)) ∧
          ‖(fredholmOpIcc a b hab.le kL hkL_icc - fredholmSECLM hab kL hkL_icc N h) u_icc‖ ≤
            C * KL * M * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
  intro hD
  obtain ⟨C_s, hCs, hstrip⟩ := seStrip_quad_and_indef_err_le hab hα0 hα1 hd0
  have hcos : 0 < Real.cos (d / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set B_d : ℝ := (b - a) / Real.cos (d / 2) ^ 2
  have hBd : 0 < B_d := div_pos (sub_pos.mpr hab) (sq_pos_of_pos hcos)
  refine ⟨C_s * B_d, by positivity, fun {kL} hkL {KL} hKL0 hKL {u} hu {M} hM0 hM N hN hh ↦ ?_⟩
  intro hkL_icc u_icc
  set h := seStepSize d α N
  obtain ⟨hπdh, _, _⟩ := seStepIds hd0 hα0 hN
  have hpt : ∀ t : Set.Icc a b,
      let f_t : ℂ → ℂ := fun z ↦ kL (t : ℝ) z * u z
      ‖(∫ s in a..b, f_t (s : ℂ)) -
          (h : ℂ) * ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
            f_t (Sinc.seReal a b (j * h) : ℂ) * (Sinc.seDeriv a b (j * h) : ℂ)‖ ≤
        C_s * B_d * KL * M * Real.exp (-Real.sqrt (Real.pi * d * α * N)) ∧
      ‖(∫ s in a..(t : ℝ), f_t (s : ℂ)) -
          ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
            f_t (Sinc.seReal a b (j * h) : ℂ) * (Sinc.seDeriv a b (j * h) : ℂ) *
              Sinc.pulledIndefSincC ℂ hab (Sinc.continuous_seReal a b) (Sinc.seReal_mem_Ioo hab)
                (fun _ ht ↦ Sinc.seReal_seInv hab ht) (Sinc.seInv_seReal hab)
                (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) j hh t‖ ≤
        C_s * B_d * KL * M * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := fun t ↦ by
    intro f_t
    have hf_hc : IsMemHC (Sinc.seDomain a b d) f_t :=
      (hkL.isMemHC_right (hD.mem_closure_of_mem_Icc t.2)).mul hu
    let Φ : ℂ → ℂ := fun ζ ↦ f_t (Sinc.seTransform a b ζ) * Sinc.seComplexDeriv a b ζ
    have hΦ_diff : DifferentiableOn ℂ Φ (Quadrature.openStrip d) :=
      (hf_hc.differentiableOn.comp (Sinc.differentiableOn_seTransform a b hd0 hdπ)
        fun ζ hζ ↦ by rw [Sinc.seDomain_def]; exact Set.mem_image_of_mem _ hζ).mul
        (differentiableOn_seComplexDeriv hd0 hdπ)
    have hΦ_bd : ∀ ζ ∈ Quadrature.openStrip d,
        ‖Φ ζ‖ ≤ (KL * M * B_d) * Real.exp (-|ζ.re|) := fun ζ hζ ↦ by
      have hζ_cl := Quadrature.openStrip_subset_closedStrip d hζ
      have hz_cl := Sinc.seTransform_mapsTo_closure a b hd0 hdπ hζ_cl
      dsimp [Φ, f_t]; rw [norm_mul, norm_mul]
      exact (mul_le_mul (mul_le_mul (hKL _ (hD.mem_closure_of_mem_Icc t.2) _ hz_cl)
        (hM _ hz_cl) (norm_nonneg _) hKL0)
        (Sinc.norm_seComplexDeriv_le hab hd0 hdπ hζ_cl) (norm_nonneg _)
        (by positivity)).trans_eq (by dsimp [B_d]; ring)
    have hres := hstrip (f := f_t) (Φ := Φ) (by positivity)
      (hf_hc.continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun _ hs ↦ hD.mem_closure_of_mem_Icc hs)
      hΦ_diff hΦ_bd (fun x ↦ by dsimp [Φ]; rw [Sinc.seTransform_ofReal, Sinc.seComplexDeriv_ofReal])
      N hN hh
    rw [show -Real.pi * d / h = -(Real.pi * d / h) by ring, hπdh] at hres
    have hrew : C_s * (KL * M * B_d) * Real.exp (-Real.sqrt (Real.pi * d * α * N)) =
        C_s * B_d * KL * M * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by ring
    rw [hrew] at hres
    exact ⟨hres.1, hres.2 t⟩
  refine ⟨(ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_,
    (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_⟩
  · rw [sub_apply, ContinuousMap.sub_apply,
      volterraOpIcc_apply_of_eqOn hab.le hkL_icc (g := u)
        (fun s ↦ restrictClosedDomainToIcc_apply hD hu s) t,
      volterraSECLM_apply, discreteVolterraCLM_def]
    refine (congrArg norm ?_).trans_le (hpt t).2
    congr 1; rw [← Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [u_icc, Sinc.genSincNode_val, h]
  · rw [sub_apply, ContinuousMap.sub_apply,
      fredholmOpIcc_apply_of_eqOn hab.le hkL_icc (g := u)
        (fun s ↦ restrictClosedDomainToIcc_apply hD hu s) t,
      fredholmSECLM_apply]
    refine (congrArg norm ?_).trans_le (hpt t).1
    congr 2; rw [← Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [u_icc, Sinc.genSincNode_val, h]

/-! ### 3. Operator-Norm Convergence of SE-Nyström Composition Terms -/

private lemma opNorm_sub_comp_fredholmSECLM_le {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hd0 : 0 < d) (hdπ : d < Real.pi) {kL k₂ : ℂ → ℂ → ℂ}
    (hkL : IsUniformKernelHC (Sinc.seDomain a b d) kL)
    (hk₂ : IsUniformKernelHC (Sinc.seDomain a b d) k₂) :
    let hD := isAdmissibleStripImageDomain_seDomain hab hd0 hdπ
    let hkL_icc := hkL.continuousOn_Icc_prod hD
    let hk₂_icc := hk₂.continuousOn_Icc_prod hD
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      let h := seStepSize d α N
      ∀ hh : 0 < h,
        ‖(volterraOpIcc a b hab.le kL hkL_icc - volterraSECLM hab kL hkL_icc N hh).comp
            (fredholmSECLM hab k₂ hk₂_icc N h)‖ ≤
          C * Real.exp (-Real.sqrt (Real.pi * d * α * N)) ∧
        ‖(fredholmOpIcc a b hab.le kL hkL_icc - fredholmSECLM hab kL hkL_icc N h).comp
            (fredholmSECLM hab k₂ hk₂_icc N h)‖ ≤
          C * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
  intro hD hkL_icc hk₂_icc
  obtain ⟨C_k, hCk, hkerr⟩ := seKernelHC_err_le hab hα0 hα1 hd0 hdπ
  obtain ⟨KL, hKL0, hKL⟩ := hkL.exists_norm_le hD.isBounded
  obtain ⟨K₂, hK₂0, hK₂⟩ := hk₂.exists_norm_le hD.isBounded
  set S₁ : ℝ := (b - a) + Real.sqrt (Real.pi * d / α) * (b - a) / 4
  have hS₁ : 0 < S₁ := by have := sub_pos.mpr hab; positivity
  set C_tot : ℝ := S₁ * (C_k * KL * K₂) + 1
  refine ⟨C_tot, by positivity, fun N hN hh ↦ ?_⟩
  set h := seStepSize d α N
  have hstep := seDeriv_step_sum_le_uniform hab hα0 hd0 hN hh rfl
  let φ : Finset.Icc (-(N : ℤ)) N → C(Set.Icc a b, ℂ) := fun i ↦
    restrictClosedDomainToIcc hD (hk₂.isMemHC_left (hD.mem_closure_of_mem_Icc
      ⟨(Sinc.seReal_mem_Ioo hab ((i : ℤ) * h)).1.le,
        (Sinc.seReal_mem_Ioo hab ((i : ℤ) * h)).2.le⟩))
  have hKN_decomp : ∀ f : C(Set.Icc a b, ℂ),
      fredholmSECLM hab k₂ hk₂_icc N h f =
        ∑ i : Finset.Icc (-(N : ℤ)) N,
          ((h : ℂ) * f (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) *
            (Sinc.seDeriv a b ((i : ℤ) * h) : ℂ)) • φ i := fun f ↦ by
    ext s; simp only [fredholmSECLM_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, φ, restrictClosedDomainToIcc_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hlin_bound : ∀ (T : C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ)) {E : ℝ}, 0 ≤ E →
      (∀ i : Finset.Icc (-(N : ℤ)) N, ‖T (φ i)‖ ≤ E) →
      ‖T.comp (fredholmSECLM hab k₂ hk₂_icc N h)‖ ≤ S₁ * E := fun T {E} hE hφ_bd ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hKN_decomp f, map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hsum : ∑ i : Finset.Icc (-(N : ℤ)) N,
        ‖T (((h : ℂ) * f (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) *
          (Sinc.seDeriv a b ((i : ℤ) * h) : ℂ)) • φ i)‖ ≤
        (E * ‖f‖) * (h * ∑ i ∈ Finset.Icc (-(N : ℤ)) N, Sinc.seDeriv a b ((i : ℝ) * h)) := by
      calc _ ≤ ∑ i : Finset.Icc (-(N : ℤ)) N,
              (E * ‖f‖ * h) * Sinc.seDeriv a b ((i : ℤ) * h) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hd_pos := Sinc.seDeriv_pos hab ((i : ℤ) * h)
            rw [map_smul, norm_smul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hh.le, Real.norm_of_nonneg hd_pos.le]
            exact (mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f _) hh.le) hd_pos.le)
              (hφ_bd i) (norm_nonneg _) (by positivity)).trans_eq (by ring)
        _ = (E * ‖f‖ * h) * ∑ i : Finset.Icc (-(N : ℤ)) N, Sinc.seDeriv a b ((i : ℤ) * h) := by
            rw [Finset.mul_sum]
        _ = (E * ‖f‖) * (h * ∑ i ∈ Finset.Icc (-(N : ℤ)) N, Sinc.seDeriv a b ((i : ℝ) * h)) := by
            rw [Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N)
              (fun i : ℤ ↦ Sinc.seDeriv a b ((i : ℝ) * h))]; ring
    exact hsum.trans ((mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq (by ring))
  have hφ_err : ∀ i : Finset.Icc (-(N : ℤ)) N,
      ‖(volterraOpIcc a b hab.le kL hkL_icc - volterraSECLM hab kL hkL_icc N hh) (φ i)‖ ≤
        C_k * KL * K₂ * Real.exp (-Real.sqrt (Real.pi * d * α * N)) ∧
      ‖(fredholmOpIcc a b hab.le kL hkL_icc - fredholmSECLM hab kL hkL_icc N h) (φ i)‖ ≤
        C_k * KL * K₂ * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := fun i ↦
    hkerr hkL hKL0 hKL (hk₂.isMemHC_left (hD.mem_closure_of_mem_Icc
      ⟨(Sinc.seReal_mem_Ioo hab _).1.le, (Sinc.seReal_mem_Ioo hab _).2.le⟩)) hK₂0
      (fun z hz ↦ hK₂ z hz _ (hD.mem_closure_of_mem_Icc
        ⟨(Sinc.seReal_mem_Ioo hab _).1.le, (Sinc.seReal_mem_Ioo hab _).2.le⟩)) N hN hh
  have hCle : S₁ * (C_k * KL * K₂) ≤ C_tot := by dsimp [C_tot]; linarith
  refine ⟨(hlin_bound _ (by positivity) fun i ↦ (hφ_err i).1).trans ?_,
    (hlin_bound _ (by positivity) fun i ↦ (hφ_err i).2).trans ?_⟩ <;>
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hCle (Real.exp_pos _).le

private lemma opNorm_sub_comp_volterraSECLM_le {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hd0 : 0 < d) (hdπ : d < Real.pi) {kL k₁ : ℂ → ℂ → ℂ}
    (hkL : IsUniformKernelHC (Sinc.seDomain a b d) kL)
    (hk₁ : IsUniformKernelHC (Sinc.seDomain a b d) k₁) :
    let hD := isAdmissibleStripImageDomain_seDomain hab hd0 hdπ
    let hkL_icc := hkL.continuousOn_Icc_prod hD
    let hk₁_icc := hk₁.continuousOn_Icc_prod hD
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      let h := seStepSize d α N
      ∀ hh : 0 < h,
        ‖(volterraOpIcc a b hab.le kL hkL_icc - volterraSECLM hab kL hkL_icc N hh).comp
            (volterraSECLM hab k₁ hk₁_icc N hh)‖ ≤ C * h ∧
        ‖(fredholmOpIcc a b hab.le kL hkL_icc - fredholmSECLM hab kL hkL_icc N h).comp
            (volterraSECLM hab k₁ hk₁_icc N hh)‖ ≤ C * h := by
  intro hD hkL_icc hk₁_icc
  obtain ⟨C_s, hCs, hstrip⟩ := seStrip_quad_and_indef_err_le hab hα0 hα1 hd0
  obtain ⟨KL, hKL0, hKL⟩ := hkL.exists_norm_le hD.isBounded
  obtain ⟨K₁, hK₁0, hK₁⟩ := hk₁.exists_norm_le hD.isBounded
  have hcos : 0 < Real.cos (d / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set B_d : ℝ := (b - a) / Real.cos (d / 2) ^ 2
  have hBd : 0 < B_d := div_pos (sub_pos.mpr hab) (sq_pos_of_pos hcos)
  set S₁ : ℝ := (b - a) + Real.sqrt (Real.pi * d / α) * (b - a) / 4
  have hS₁ : 0 < S₁ := by have := sub_pos.mpr hab; positivity
  set C₀ : ℝ := C_s * (KL * K₁ * B_d * (5 / (2 * Real.pi ^ 2 * d)))
  set C_tot : ℝ := S₁ * C₀ + 1
  refine ⟨C_tot, by positivity, fun N hN hh ↦ ?_⟩
  set h := seStepSize d α N
  have hstep := seDeriv_step_sum_le_uniform hab hα0 hd0 hN hh rfl
  let pJ : ℤ → C(Set.Icc a b, ℂ) := fun j ↦
    Sinc.pulledIndefSincC ℂ hab (Sinc.continuous_seReal a b) (Sinc.seReal_mem_Ioo hab)
      (fun _ ht ↦ Sinc.seReal_seInv hab ht) (Sinc.seInv_seReal hab)
      (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) j hh
  let ψ : Finset.Icc (-(N : ℤ)) N → C(Set.Icc a b, ℂ) := fun j ↦
    restrictClosedDomainToIcc hD (hk₁.isMemHC_left (hD.mem_closure_of_mem_Icc
      ⟨(Sinc.seReal_mem_Ioo hab ((j : ℤ) * h)).1.le,
        (Sinc.seReal_mem_Ioo hab ((j : ℤ) * h)).2.le⟩)) * pJ (j : ℤ)
  have hVN_decomp : ∀ f : C(Set.Icc a b, ℂ),
      volterraSECLM hab k₁ hk₁_icc N hh f =
        ∑ j : Finset.Icc (-(N : ℤ)) N,
          (f (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h j) *
            (Sinc.seDeriv a b ((j : ℤ) * h) : ℂ)) • ψ j := fun f ↦ by
    ext s; simp only [volterraSECLM_apply, discreteVolterraCLM_def, ContinuousMap.coe_sum,
      Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, ψ, pJ, ContinuousMap.mul_apply,
      restrictClosedDomainToIcc_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hlin_bound : ∀ (T : C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ)) {E : ℝ}, 0 ≤ E →
      (∀ j : Finset.Icc (-(N : ℤ)) N, ‖T (ψ j)‖ ≤ E * h ^ 2) →
      ‖T.comp (volterraSECLM hab k₁ hk₁_icc N hh)‖ ≤ (S₁ * E) * h := fun T {E} hE hψ_bd ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hVN_decomp f, map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hsum : ∑ j : Finset.Icc (-(N : ℤ)) N,
        ‖T ((f (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h j) *
          (Sinc.seDeriv a b ((j : ℤ) * h) : ℂ)) • ψ j)‖ ≤
        (E * h * ‖f‖) * (h * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Sinc.seDeriv a b ((j : ℝ) * h)) := by
      calc _ ≤ ∑ j : Finset.Icc (-(N : ℤ)) N,
              (E * h ^ 2 * ‖f‖) * Sinc.seDeriv a b ((j : ℤ) * h) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hd_pos := Sinc.seDeriv_pos hab ((j : ℤ) * h)
            rw [map_smul, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
            exact (mul_le_mul (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f _)
              hd_pos.le) (hψ_bd j) (norm_nonneg _) (by positivity)).trans_eq (by ring)
        _ = (E * h ^ 2 * ‖f‖) * ∑ j : Finset.Icc (-(N : ℤ)) N, Sinc.seDeriv a b ((j : ℤ) * h) := by
            rw [Finset.mul_sum]
        _ = (E * h * ‖f‖) *
              (h * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Sinc.seDeriv a b ((j : ℝ) * h)) := by
            rw [Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N)
              (fun j : ℤ ↦ Sinc.seDeriv a b ((j : ℝ) * h))]; ring
    exact hsum.trans ((mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq (by ring))
  have hnode_proj : ∀ i : Finset.Icc (-(N : ℤ)) N,
      Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i =
        Set.projIcc a b hab.le (Sinc.seReal a b ((i : ℤ) * h)) := fun i ↦ by
    apply Subtype.ext
    simp [Sinc.genSincNode_val, Set.projIcc_of_mem hab.le
      ⟨(Sinc.seReal_mem_Ioo hab _).1.le, (Sinc.seReal_mem_Ioo hab _).2.le⟩]
  have hψ_err : ∀ j : Finset.Icc (-(N : ℤ)) N,
      ‖(volterraOpIcc a b hab.le kL hkL_icc - volterraSECLM hab kL hkL_icc N hh) (ψ j)‖ ≤
        C₀ * h ^ 2 ∧
      ‖(fredholmOpIcc a b hab.le kL hkL_icc - fredholmSECLM hab kL hkL_icc N h) (ψ j)‖ ≤
        C₀ * h ^ 2 := fun j ↦ by
    have hxj_cl : (Sinc.seReal a b ((j : ℤ) * h) : ℂ) ∈ closure (Sinc.seDomain a b d) :=
      hD.mem_closure_of_mem_Icc ⟨(Sinc.seReal_mem_Ioo hab _).1.le, (Sinc.seReal_mem_Ioo hab _).2.le⟩
    have hpt : ∀ t : Set.Icc a b,
        let f_t : ℂ → ℂ := fun z ↦
          kL (t : ℝ) z * k₁ z (Sinc.seReal a b ((j : ℤ) * h)) *
            pJ (j : ℤ) (Set.projIcc a b hab.le z.re)
        ‖(∫ s in a..b, f_t (s : ℂ)) -
            (h : ℂ) * ∑ i ∈ Finset.Icc (-(N : ℤ)) N,
              f_t (Sinc.seReal a b (i * h) : ℂ) * (Sinc.seDeriv a b (i * h) : ℂ)‖ ≤ C₀ * h ^ 2 ∧
        ‖(∫ s in a..(t : ℝ), f_t (s : ℂ)) -
            ∑ i ∈ Finset.Icc (-(N : ℤ)) N,
              f_t (Sinc.seReal a b (i * h) : ℂ) * (Sinc.seDeriv a b (i * h) : ℂ) * pJ i t‖ ≤
          C₀ * h ^ 2 := fun t ↦ by
      intro f_t
      have hk_hc : IsMemHC (Sinc.seDomain a b d)
          (fun z ↦ kL (t : ℝ) z * k₁ z (Sinc.seReal a b ((j : ℤ) * h))) :=
        (hkL.isMemHC_right (hD.mem_closure_of_mem_Icc t.2)).mul (hk₁.isMemHC_left hxj_cl)
      have hf_cont : ContinuousOn (fun s : ℝ ↦ f_t (s : ℂ)) (Set.Icc a b) :=
        (hk_hc.continuousOn.comp Complex.continuous_ofReal.continuousOn
          fun _ hs ↦ hD.mem_closure_of_mem_Icc hs).mul
          ((pJ (j : ℤ)).continuous.comp continuous_projIcc).continuousOn
      let Φ : ℂ → ℂ := fun ζ ↦
        kL (t : ℝ) (Sinc.seTransform a b ζ) *
          k₁ (Sinc.seTransform a b ζ) (Sinc.seReal a b ((j : ℤ) * h)) *
          Sinc.complexIndefBasis (j : ℤ) h ζ * Sinc.seComplexDeriv a b ζ
      have hΦ_diff : DifferentiableOn ℂ Φ (Quadrature.openStrip d) :=
        ((hk_hc.differentiableOn.comp (Sinc.differentiableOn_seTransform a b hd0 hdπ)
          fun ζ hζ ↦ by rw [Sinc.seDomain_def]; exact Set.mem_image_of_mem _ hζ).mul
          (Sinc.differentiable_complexIndefBasis (j : ℤ) h).differentiableOn).mul
          (differentiableOn_seComplexDeriv hd0 hdπ)
      set K_j : ℝ :=
        KL * K₁ * B_d * ((5 * h ^ 2 / (Real.pi ^ 2 * d)) * Real.sinh (Real.pi * d / h))
      have hΦ_bd : ∀ ζ ∈ Quadrature.openStrip d, ‖Φ ζ‖ ≤ K_j * Real.exp (-|ζ.re|) := fun ζ hζ ↦ by
        have hζ_cl := Quadrature.openStrip_subset_closedStrip d hζ
        have hz_cl := Sinc.seTransform_mapsTo_closure a b hd0 hdπ hζ_cl
        dsimp [Φ]; rw [norm_mul, norm_mul, norm_mul]
        have h1 := mul_le_mul (hKL _ (hD.mem_closure_of_mem_Icc t.2) _ hz_cl)
          (hK₁ _ hz_cl _ hxj_cl) (norm_nonneg _) hKL0
        have h2 := mul_le_mul h1 (norm_complexIndefBasis_le_openStrip hd0 hh (j : ℤ) hζ)
          (norm_nonneg _) (by positivity)
        exact (mul_le_mul h2 (Sinc.norm_seComplexDeriv_le hab hd0 hdπ hζ_cl) (norm_nonneg _)
          (by positivity)).trans_eq (by dsimp [K_j, B_d]; ring)
      have hpull : ∀ x : ℝ, f_t (Sinc.seReal a b x : ℂ) * (Sinc.seDeriv a b x : ℂ) = Φ (x : ℂ) := by
        intro x
        have hx_ioo := Sinc.seReal_mem_Ioo hab x
        dsimp [f_t, Φ]
        rw [Set.projIcc_of_mem hab.le ⟨hx_ioo.1.le, hx_ioo.2.le⟩, Sinc.seTransform_ofReal,
          Sinc.seComplexDeriv_ofReal, Sinc.complexIndefBasis_ofReal]
        dsimp [pJ]
        rw [Sinc.pulledIndefSincC_apply_Ioo _ _ _ _ _ _ _ _ _ _ hx_ioo, Sinc.seInv_seReal hab]
        rfl
      have hres := hstrip (f := f_t) (Φ := Φ) (by positivity) hf_cont hΦ_diff hΦ_bd hpull N hN hh
      have hcancel : C_s * K_j * Real.exp (-Real.pi * d / h) ≤ C₀ * h ^ 2 := by
        have hse := sinh_mul_exp_neg_le_half (Real.pi * d / h)
        rw [show -(Real.pi * d / h) = -Real.pi * d / h by ring] at hse
        have hrew : C_s * K_j * Real.exp (-Real.pi * d / h) =
            (C_s * (KL * K₁ * B_d * (5 * h ^ 2 / (Real.pi ^ 2 * d)))) *
              (Real.sinh (Real.pi * d / h) * Real.exp (-Real.pi * d / h)) := by dsimp [K_j]; ring
        rw [hrew]
        exact (mul_le_mul_of_nonneg_left hse (by positivity)).trans_eq (by dsimp [C₀]; ring)
      exact ⟨hres.1.trans hcancel, (hres.2 t).trans hcancel⟩
    refine ⟨(ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_,
      (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_⟩
    · rw [sub_apply, ContinuousMap.sub_apply,
        volterraOpIcc_apply_of_eqOn hab.le hkL_icc
          (g := fun z ↦ k₁ z (Sinc.seReal a b ((j : ℤ) * h)) *
            pJ (j : ℤ) (Set.projIcc a b hab.le z.re))
          (fun s ↦ by simp [ψ, Set.projIcc_of_mem hab.le s.2]) t,
        volterraSECLM_apply, discreteVolterraCLM_def]
      refine (congrArg norm ?_).trans_le (hpt t).2
      congr 1
      · exact intervalIntegral.integral_congr fun s _ ↦ by ring
      · rw [← Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [ψ]
        rw [hnode_proj i, Set.projIcc_of_mem hab.le
          ⟨(Sinc.seReal_mem_Ioo hab _).1.le, (Sinc.seReal_mem_Ioo hab _).2.le⟩,
          restrictClosedDomainToIcc_apply]
        dsimp only [pJ]; ring
    · rw [sub_apply, ContinuousMap.sub_apply,
        fredholmOpIcc_apply_of_eqOn hab.le hkL_icc
          (g := fun z ↦ k₁ z (Sinc.seReal a b ((j : ℤ) * h)) *
            pJ (j : ℤ) (Set.projIcc a b hab.le z.re))
          (fun s ↦ by simp [ψ, Set.projIcc_of_mem hab.le s.2]) t,
        fredholmSECLM_apply]
      refine (congrArg norm ?_).trans_le (hpt t).1
      congr 1
      · exact intervalIntegral.integral_congr fun s _ ↦ by ring
      · congr 1; rw [← Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [ψ]
        rw [hnode_proj i, Set.projIcc_of_mem hab.le
          ⟨(Sinc.seReal_mem_Ioo hab _).1.le, (Sinc.seReal_mem_Ioo hab _).2.le⟩,
          restrictClosedDomainToIcc_apply]
        dsimp only [pJ]; ring
  have hCle : S₁ * C₀ ≤ C_tot := by dsimp [C_tot]; linarith
  refine ⟨(hlin_bound _ (by positivity) fun j ↦ (hψ_err j).1).trans
      (mul_le_mul_of_nonneg_right hCle hh.le),
    (hlin_bound _ (by positivity) fun j ↦ (hψ_err j).2).trans
      (mul_le_mul_of_nonneg_right hCle hh.le)⟩

/-- Explicit operator-norm decay bound for `‖(X - X_N) ∘ X_N‖` in the SE-Nyström discretization,
controlling all four terms `(V - V_N) V_N`, `(V - V_N) K_N`, `(K - K_N) V_N`, and
`(K - K_N) K_N`. -/
theorem opNorm_seNystrom_comp_le {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hd0 : 0 < d) (hdπ : d < Real.pi) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC (Sinc.seDomain a b d) k₁)
    (hk₂ : IsUniformKernelHC (Sinc.seDomain a b d) k₂) :
    let hD := isAdmissibleStripImageDomain_seDomain hab hd0 hdπ
    let hk₁_icc := hk₁.continuousOn_Icc_prod hD
    let hk₂_icc := hk₂.continuousOn_Icc_prod hD
    let X := volterraOpIcc a b hab.le k₁ hk₁_icc + fredholmOpIcc a b hab.le k₂ hk₂_icc
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      let h := seStepSize d α N
      ∀ hh : 0 < h,
        let Xn := volterraSECLM hab k₁ hk₁_icc N hh + fredholmSECLM hab k₂ hk₂_icc N h
        ‖(X - Xn).comp Xn‖ ≤ C * (Real.exp (-Real.sqrt (Real.pi * d * α * N)) + h) := by
  intro hD hk₁_icc hk₂_icc X
  obtain ⟨C₁, hC₁, hVK⟩ := opNorm_sub_comp_fredholmSECLM_le hab hα0 hα1 hd0 hdπ hk₁ hk₂
  obtain ⟨C₂, hC₂, hKK⟩ := opNorm_sub_comp_fredholmSECLM_le hab hα0 hα1 hd0 hdπ hk₂ hk₂
  obtain ⟨C₃, hC₃, hVV⟩ := opNorm_sub_comp_volterraSECLM_le hab hα0 hα1 hd0 hdπ hk₁ hk₁
  obtain ⟨C₄, hC₄, hKV⟩ := opNorm_sub_comp_volterraSECLM_le hab hα0 hα1 hd0 hdπ hk₂ hk₁
  set C : ℝ := max (C₁ + C₂) (C₃ + C₄)
  refine ⟨C, lt_of_lt_of_le (by positivity : 0 < C₁ + C₂) (le_max_left _ _), fun N hN hh ↦ ?_⟩
  intro Xn
  set h := seStepSize d α N
  set V := volterraOpIcc a b hab.le k₁ hk₁_icc
  set K := fredholmOpIcc a b hab.le k₂ hk₂_icc
  set VN := volterraSECLM hab k₁ hk₁_icc N hh
  set KN := fredholmSECLM hab k₂ hk₂_icc N h
  have hexp : (X - Xn).comp Xn =
      ((V - VN).comp VN + (V - VN).comp KN) + ((K - KN).comp VN + (K - KN).comp KN) := by
    ext f t; simp [X, Xn, V, K, VN, KN]; ring
  have htri : ‖(X - Xn).comp Xn‖ ≤
      ‖(V - VN).comp VN‖ + ‖(V - VN).comp KN‖ + ‖(K - KN).comp VN‖ + ‖(K - KN).comp KN‖ := by
    rw [hexp]
    linarith [norm_add_le ((V - VN).comp VN + (V - VN).comp KN)
        ((K - KN).comp VN + (K - KN).comp KN),
      norm_add_le ((V - VN).comp VN) ((V - VN).comp KN),
      norm_add_le ((K - KN).comp VN) ((K - KN).comp KN)]
  have b1 := (hVV N hN hh).1
  have b2 := (hVK N hN hh).1
  have b3 := (hKV N hN hh).2
  have b4 := (hKK N hN hh).2
  have hle1 : (C₁ + C₂) * Real.exp (-Real.sqrt (Real.pi * d * α * N)) ≤
      C * Real.exp (-Real.sqrt (Real.pi * d * α * N)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hle2 : (C₃ + C₄) * h ≤ C * h := mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le
  linarith

/-- Operator-norm convergence `‖(X - X_N) ∘ X_N‖ → 0` as `N → ∞` for the SE-Nyström operator
sequence `X_N = V_N^{SE} + K_N^{SE}` with step size `h = seStepSize d α N`. -/
theorem tendsto_opNorm_seNystrom_comp {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hd0 : 0 < d) (hdπ : d < Real.pi) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC (Sinc.seDomain a b d) k₁)
    (hk₂ : IsUniformKernelHC (Sinc.seDomain a b d) k₂) :
    let hD := isAdmissibleStripImageDomain_seDomain hab hd0 hdπ
    let hk₁_icc := hk₁.continuousOn_Icc_prod hD
    let hk₂_icc := hk₂.continuousOn_Icc_prod hD
    let X := volterraOpIcc a b hab.le k₁ hk₁_icc + fredholmOpIcc a b hab.le k₂ hk₂_icc
    let Xseq : ℕ → C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ) := fun N ↦
      if hN : 1 ≤ N then
        volterraSECLM hab k₁ hk₁_icc N (seStepSize_pos hd0 hα0 hN) +
          fredholmSECLM hab k₂ hk₂_icc N (seStepSize d α N)
      else 0
    Tendsto (fun N : ℕ ↦ ‖(X - Xseq N).comp (Xseq N)‖) atTop (𝓝 0) := by
  intro hD hk₁_icc hk₂_icc X Xseq
  obtain ⟨C, hC, hbd⟩ := opNorm_seNystrom_comp_le hab hα0 hα1 hd0 hdπ hk₁ hk₂
  have hN_top : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsqrt_top : Tendsto (fun N : ℕ ↦ Real.sqrt (Real.pi * d * α * N)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ by
      obtain ⟨N₀, hN₀⟩ := (Filter.tendsto_atTop_atTop.mp
        (hN_top.const_mul_atTop (by positivity : 0 < Real.pi * d * α))) (max M 0 ^ 2)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      calc M ≤ max M 0 := le_max_left M 0
        _ = Real.sqrt (max M 0 ^ 2) := (Real.sqrt_sq (le_max_right M 0)).symm
        _ ≤ Real.sqrt (Real.pi * d * α * N) := Real.sqrt_le_sqrt (hN₀ N hN)
  have hexp_zero : Tendsto (fun N : ℕ ↦ Real.exp (-Real.sqrt (Real.pi * d * α * N)))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsqrt_top)
  have hh_zero : Tendsto (fun N : ℕ ↦ seStepSize d α N) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun N : ℕ ↦ Real.pi * d / (α * (N : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hN_top.const_mul_atTop hα0)
    have hsq : Tendsto (fun N : ℕ ↦ Real.sqrt (Real.pi * d / (α * (N : ℝ)))) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hdiv
    simpa only [seStepSize_def] using hsq
  have hrhs : Tendsto (fun N : ℕ ↦ C * (Real.exp (-Real.sqrt (Real.pi * d * α * N)) +
      seStepSize d α N)) atTop (𝓝 0) := by
    simpa [add_zero, mul_zero] using (hexp_zero.add hh_zero).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  dsimp only [Xseq]; simp only [hN, ↓reduceDIte]
  exact hbd N hN (seStepSize_pos hd0 hα0 hN)

/-! ### 4. SE-Nyström Error Estimate and Collocation Equivalences -/

/-- Eventual unique solvability and root-exponential $O(e^{-\sqrt{\pi d \alpha N}})$ error bound
for the SE-Nyström equation `w - (V_N^{SE} + K_N^{SE}) w = g` on `C(Set.Icc a b, ℂ)`. -/
theorem seNystrom_error_le {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hd0 : 0 < d) (hdπ : d < Real.pi) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC (Sinc.seDomain a b d) k₁)
    (hk₂ : IsUniformKernelHC (Sinc.seDomain a b d) k₂)
    {g : ℂ → ℂ} (hg : IsMemHC (Sinc.seDomain a b d) g)
    (hinj : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hab.le k₁
          (hk₁.continuousOn_Icc_prod (isAdmissibleStripImageDomain_seDomain hab hd0 hdπ)) +
        fredholmOpIcc a b hab.le k₂
          (hk₂.continuousOn_Icc_prod (isAdmissibleStripImageDomain_seDomain hab hd0 hdπ))) f = 0 →
        f = 0) :
    let hD := isAdmissibleStripImageDomain_seDomain hab hd0 hdπ
    let hk₁_icc := hk₁.continuousOn_Icc_prod hD
    let hk₂_icc := hk₂.continuousOn_Icc_prod hD
    let g_icc := restrictClosedDomainToIcc hD hg
    let u_icc := (oneSubVFIECLE hab.le hk₁_icc hk₂_icc hinj).symm g_icc
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C > 0, ∀ N ≥ N₀,
      let h := seStepSize d α N
      ∀ hh : 0 < h,
        let Xn := volterraSECLM hab k₁ hk₁_icc N hh + fredholmSECLM hab k₂ hk₂_icc N h
        (∃! w : C(Set.Icc a b, ℂ), w - Xn w = g_icc) ∧
          ∀ w : C(Set.Icc a b, ℂ), w - Xn w = g_icc →
            ‖u_icc - w‖ ≤ C * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
  intro hD hk₁_icc hk₂_icc g_icc u_icc
  let X : C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ) :=
    volterraOpIcc a b hab.le k₁ hk₁_icc + fredholmOpIcc a b hab.le k₂ hk₂_icc
  let Xseq : ℕ → C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ) := fun N ↦
    if hN : 1 ≤ N then
      volterraSECLM hab k₁ hk₁_icc N (seStepSize_pos hd0 hα0 hN) +
        fredholmSECLM hab k₂ hk₂_icc N (seStepSize d α N)
    else 0
  have hXseq_comp : ∀ N : ℕ, IsCompactOperator (Xseq N) := fun N ↦ by
    dsimp [Xseq]; split_ifs with hN
    · exact isCompactOperator_volterraSECLM_add_fredholmSECLM hab k₁ k₂ hk₁_icc hk₂_icc N _
    · exact isCompactOperator_zero
  obtain ⟨K₁, hK₁0, hK₁⟩ := hk₁.exists_norm_le hD.isBounded
  obtain ⟨K₂, hK₂0, hK₂⟩ := hk₂.exists_norm_le hD.isBounded
  have hXseq_bdd : ∃ B : ℝ, ∀ᶠ N in atTop, ‖Xseq N‖ ≤ B := by
    refine ⟨(11 / 10 * K₁ + K₂) * ((b - a) + Real.sqrt (Real.pi * d / α) * (b - a) / 4), ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    dsimp [Xseq]; simp only [hN, ↓reduceDIte]
    have hbd := opNorm_volterraSECLM_add_fredholmSECLM_le hab k₁ k₂ hk₁_icc hk₂_icc N
      (seStepSize_pos hd0 hα0 hN)
      (fun t ht s hs ↦ hK₁ _ (hD.mem_closure_of_mem_Icc ht) _ (hD.mem_closure_of_mem_Icc hs))
      (fun t ht s hs ↦ hK₂ _ (hD.mem_closure_of_mem_Icc ht) _ (hD.mem_closure_of_mem_Icc hs))
    refine hbd.trans ?_
    have hh_le := seStepSize_le_sqrt hα0 hd0 hN
    have := sub_pos.mpr hab; gcongr
  let e := oneSubVFIECLE hab.le hk₁_icc hk₂_icc hinj
  have he : e.toContinuousLinearMap = ContinuousLinearMap.id ℂ C(Set.Icc a b, ℂ) - X :=
    oneSubVFIECLE_toContinuousLinearMap hab.le hk₁_icc hk₂_icc hinj
  obtain ⟨N₀, hN₀, C_inv, hCinv, hatk⟩ := ContinuousLinearMap.exists_atkinsonPerturbation_of_tendsto
    e he hXseq_comp (tendsto_opNorm_seNystrom_comp hab hα0 hα1 hd0 hdπ hk₁ hk₂) hXseq_bdd
  let g_hc : HCSpace (Sinc.seDomain a b d) := mkHCSpace hD.isBounded hg
  have hg_eq : restrictIccCLM hD g_hc = g_icc := by
    ext t; simp [g_hc, g_icc, hD.mem_closure_of_mem_Icc t.2]
  let u_hc : HCSpace (Sinc.seDomain a b d) := (oneSubVFIEHCCLEOfIcc hD hk₁ hk₂ hinj).symm g_hc
  have hu_eq : restrictClosedDomainToIcc hD (isMemHC_hcEval u_hc) = u_icc := by
    have h1 : restrictIccCLM hD u_hc = u_icc := by
      rw [restrictIccCLM_oneSubVFIEHCCLEOfIcc_symm, hg_eq]
    rw [← h1]; ext t; rw [restrictClosedDomainToIcc_apply, restrictIccCLM_apply]
  have hu_sol : u_icc - X u_icc = g_icc := by
    have h := e.apply_symm_apply g_icc
    rw [oneSubVFIECLE_apply] at h
    simpa [X, sub_sub] using h
  obtain ⟨C_k, hCk, hkerr⟩ := seKernelHC_err_le hab hα0 hα1 hd0 hdπ
  set C_res : ℝ := C_k * (K₁ + K₂) * ‖u_hc‖ + 1
  refine ⟨N₀, hN₀, C_inv * C_res, by positivity, fun N hN hh ↦ ?_⟩
  intro Xn
  have hN1 : 1 ≤ N := hN₀.trans hN
  obtain ⟨eN, heN_clm, _, heN_sol⟩ := hatk N hN
  have hXseqN : Xseq N = Xn := by dsimp [Xseq, Xn]; simp only [hN1, ↓reduceDIte]
  rw [hXseqN] at heN_clm heN_sol
  obtain ⟨huniq, herr_symm⟩ := heN_sol g_icc u_icc hu_sol
  refine ⟨huniq, fun w hw ↦ ?_⟩
  have hw_eq : w = eN.symm g_icc := by
    have hsymm : eN.symm g_icc - Xn (eN.symm g_icc) = g_icc := by
      have h := congr_arg (fun T ↦ T (eN.symm g_icc)) heN_clm
      simpa using h.symm
    exact huniq.unique hw hsymm
  rw [hw_eq]
  refine herr_symm.trans ?_
  have hV_err := (hkerr hk₁ hK₁0 hK₁ (isMemHC_hcEval u_hc) (norm_nonneg u_hc)
    (fun z _ ↦ norm_hcEval_le u_hc z) N hN1 hh).1
  have hK_err := (hkerr hk₂ hK₂0 hK₂ (isMemHC_hcEval u_hc) (norm_nonneg u_hc)
    (fun z _ ↦ norm_hcEval_le u_hc z) N hN1 hh).2
  rw [hu_eq] at hV_err hK_err
  have hsplit : (X - Xn) u_icc =
      (volterraOpIcc a b hab.le k₁ hk₁_icc - volterraSECLM hab k₁ hk₁_icc N hh) u_icc +
        (fredholmOpIcc a b hab.le k₂ hk₂_icc -
          fredholmSECLM hab k₂ hk₂_icc N (seStepSize d α N)) u_icc := by
    ext t; simp [X, Xn]; ring
  have hres_bound : ‖(X - Xn) u_icc‖ ≤ C_res * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
    rw [hsplit]
    have htri := (norm_add_le _ _).trans (add_le_add hV_err hK_err)
    have hadd : C_k * K₁ * ‖u_hc‖ * Real.exp (-Real.sqrt (Real.pi * d * α * N)) +
        C_k * K₂ * ‖u_hc‖ * Real.exp (-Real.sqrt (Real.pi * d * α * N)) =
        (C_k * (K₁ + K₂) * ‖u_hc‖) * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by ring
    have hle : C_k * (K₁ + K₂) * ‖u_hc‖ ≤ C_res := by dsimp [C_res]; linarith
    exact htri.trans (hadd ▸ mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)
  exact (mul_le_mul_of_nonneg_left hres_bound hCinv.le).trans_eq (by ring)

/-- Equivalence between unique solvability of the projected SE-collocation operator equation and
the finite-dimensional linear system `(1 - V_n^{SE} - K_n^{SE}) c = g_n^{SE}`, together with the
representation `v = vSEApprox hab N hh c`. -/
theorem seCollocation_system_equiv {a b : ℝ} (hab : a < b) (k₁ k₂ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (g : C(Set.Icc a b, ℂ)) :
    let P := projSECLM hab N hh
    let Kn := volterraSECLM hab k₁ hk₁ N hh + fredholmSECLM hab k₂ hk₂ N h
    let A := volterraSEMatrix a b k₁ N h + fredholmSEMatrix a b k₂ N h
    let b_vec : Finset.Icc (-(N : ℤ)) N → ℂ :=
      fun i ↦ g (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i)
    ((∃! v : C(Set.Icc a b, ℂ), v - P (Kn v) = P g) ↔
      ∃! c : Finset.Icc (-(N : ℤ)) N → ℂ, (1 - A) *ᵥ c = b_vec) ∧
    ((∃! v : C(Set.Icc a b, ℂ), v - P (Kn v) = P g) ↔ IsUnit (1 - A)) ∧
    (∀ (v : C(Set.Icc a b, ℂ)) (c : Finset.Icc (-(N : ℤ)) N → ℂ),
      IsUnit (1 - A) → v - P (Kn v) = P g → (1 - A) *ᵥ c = b_vec →
        v = vSEApprox hab N hh c) := by
  intro P Kn A b_vec
  have hcol_iff : (∃! v : C(Set.Icc a b, ℂ), v - P (Kn v) = P g) ↔ IsUnit (1 - A) := by
    simpa [P, Kn, A, projSECLM_def] using seCollocation_iff_isUnit_matrix hab k₁ k₂ hk₁ hk₂ N hh g
  refine ⟨hcol_iff.trans (Matrix.existsUnique_mulVec_iff_isUnit b_vec).symm, hcol_iff,
    fun v c hA hv hc ↦ ?_⟩
  have hc_eq : c = (1 - A)⁻¹ *ᵥ b_vec :=
    (Matrix.mulVec_eq_iff_eq_nonsing_inv_mulVec hA c b_vec).mp hc
  have hrec := (seNystrom_iff_seCollocation_and_eq hab k₁ k₂ hk₁ hk₂ N hh g).2.2 hA
  have hv_card : vSEApprox hab N hh c - P (Kn (vSEApprox hab N hh c)) = P g := by
    rw [hc_eq, vSEApprox_def]; simpa [P, Kn, A, b_vec, projSECLM_def] using hrec.1.1
  exact (hcol_iff.mpr hA).unique hv hv_card

/-- Equivalence between unique solvability of the SE-Nyström equation and the projected
SE-collocation equation, together with `v = projSECLM hab N hh w` and `w = g + (V_N + K_N) v`. -/
theorem seNystrom_collocation_equiv {a b : ℝ} (hab : a < b) (k₁ k₂ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (g : C(Set.Icc a b, ℂ)) :
    let P := projSECLM hab N hh
    let Kn := volterraSECLM hab k₁ hk₁ N hh + fredholmSECLM hab k₂ hk₂ N h
    ((∃! w : C(Set.Icc a b, ℂ), w - Kn w = g) ↔
      (∃! v : C(Set.Icc a b, ℂ), v - P (Kn v) = P g)) ∧
    (∀ (w v : C(Set.Icc a b, ℂ)),
      (∃! w' : C(Set.Icc a b, ℂ), w' - Kn w' = g) →
      w - Kn w = g → v - P (Kn v) = P g →
        v = P w ∧ w = g + Kn v) := by
  intro P Kn
  have hPK : Kn.comp P = Kn := by
    simpa [P, Kn, projSECLM_def, volterraSECLM_def, fredholmSECLM_def] using
      discreteNystrom_comp_genSincProjectorCLM hab (Sinc.continuous_seReal a b)
        (Sinc.seReal_mem_Ioo hab) (fun _ ↦ Sinc.seReal_seInv hab) (Sinc.seInv_seReal hab)
        (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) (Sinc.seDeriv a b)
        k₁ k₂ hk₁ hk₂ N hh
  exact ⟨ContinuousLinearMap.existsUnique_sub_eq_iff_collocation hPK g,
    fun _ _ huniq hw hv ↦
      ContinuousLinearMap.collocation_eq_proj_and_nystrom_eq_of_existsUnique hPK huniq hw hv⟩

/-! ### 5. Main SE-Sinc Collocation Convergence Theorem -/

/-- Main convergence theorem for the improved SE-Sinc collocation method: under uniform
`HC(seDomain)` kernel regularity, uniform left-variable `M_α(seDomain)` regularity of `k₁`, `k₂`,
and `g ∈ M_α(seDomain)` (`0 < α ≤ 1`, `0 < d < π`), and triviality of the homogeneous kernel on
`C(Set.Icc a b, ℂ)`, the Volterra–Fredholm equation has a unique solution `u_hc ∈ M_α(seDomain)`
whose restriction `u_icc` is the unique `C(Set.Icc a b, ℂ)` solution, and for all sufficiently
large `N` with `h = seStepSize d α N`, the collocation matrix `1 - V_n^{SE} - K_n^{SE}` is
invertible and the collocation approximation `vSEApprox` satisfies
`‖u_icc - vSEApprox hab N hh c‖ ≤ C * √N * exp(-√(π d α N))`. -/
theorem seSincCollocation_convergence {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hd0 : 0 < d) (hdπ : d < Real.pi) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC (Sinc.seDomain a b d) k₁)
    (hk₂ : IsUniformKernelHC (Sinc.seDomain a b d) k₂)
    (hk₁_α : IsUniformLeftMAlpha a b α (Sinc.seDomain a b d) k₁)
    (hk₂_α : IsUniformLeftMAlpha a b α (Sinc.seDomain a b d) k₂)
    {g : ℂ → ℂ} (hg : IsMemMAlpha a b α (Sinc.seDomain a b d) g)
    (hinj : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hab.le k₁
          (hk₁.continuousOn_Icc_prod (isAdmissibleStripImageDomain_seDomain hab hd0 hdπ)) +
        fredholmOpIcc a b hab.le k₂
          (hk₂.continuousOn_Icc_prod (isAdmissibleStripImageDomain_seDomain hab hd0 hdπ))) f = 0 →
        f = 0) :
    let hD := isAdmissibleStripImageDomain_seDomain hab hd0 hdπ
    let hk₁_icc := hk₁.continuousOn_Icc_prod hD
    let hk₂_icc := hk₂.continuousOn_Icc_prod hD
    let g_icc := restrictClosedDomainToIcc hD hg.isMemHC
    ∃ (u_hc : HCSpace (Sinc.seDomain a b d)) (u_icc : C(Set.Icc a b, ℂ)),
      u_hc.MemMAlpha a b α ∧
      u_icc = restrictIccCLM hD u_hc ∧
      IsVFIESolutionIcc a b hab.le k₁ k₂ hk₁_icc hk₂_icc g_icc u_icc ∧
      (∀ u' : C(Set.Icc a b, ℂ),
        IsVFIESolutionIcc a b hab.le k₁ k₂ hk₁_icc hk₂_icc g_icc u' → u' = u_icc) ∧
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C > 0, ∀ N ≥ N₀,
        let h := seStepSize d α N
        ∀ hh : 0 < h,
          let A := volterraSEMatrix a b k₁ N h + fredholmSEMatrix a b k₂ N h
          IsUnit (1 - A) ∧
            ∀ c : Finset.Icc (-(N : ℤ)) N → ℂ,
              (1 - A) *ᵥ c =
                  (fun i ↦ g_icc (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i)) →
                ‖u_icc - vSEApprox hab N hh c‖ ≤
                  C * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
  intro hD hk₁_icc hk₂_icc g_icc
  let g_hc : HCSpace (Sinc.seDomain a b d) := mkHCSpace hD.isBounded hg.isMemHC
  have hg_mα : g_hc.MemMAlpha a b α :=
    (mkHCSpace_memMAlpha_iff hD.isBounded hD.left_mem_closure hD.right_mem_closure
      hg.isMemHC).mpr hg
  have hg_eq : restrictIccCLM hD g_hc = g_icc := by
    ext t; simp [g_hc, g_icc, hD.mem_closure_of_mem_Icc t.2]
  obtain ⟨u_hc, ⟨hu_mα, hu_hc_sol⟩, _⟩ :=
    existsUnique_vfie_memMAlpha_of_icc hα0 hα1 hD hk₁ hk₂ hinj hk₁_α hk₂_α hg_mα
  let u_icc : C(Set.Icc a b, ℂ) := restrictIccCLM hD u_hc
  obtain ⟨hu_icc_sol, hu_icc_symm⟩ :=
    restrictIccCLM_eq_unique_vfie_icc hD hk₁ hk₂ hinj hu_hc_sol
  rw [hg_eq] at hu_icc_sol hu_icc_symm
  obtain ⟨_, _, hu_icc_uniq⟩ := existsUnique_vfie_icc hab.le hk₁_icc hk₂_icc hinj g_icc
  have hu_isMAlpha : IsMemMAlpha a b α (Sinc.seDomain a b d) (hcEval u_hc) :=
    (HCSpace.memMAlpha_iff_isMemMAlpha_hcEval u_hc).mp hu_mα
  have hu_rest : u_icc = restrictClosedDomainToIcc hD hu_isMAlpha.isMemHC := by
    ext t; rw [restrictIccCLM_apply, restrictClosedDomainToIcc_apply]
  obtain ⟨C_proj, hCproj, hproj_err⟩ :=
    norm_sub_projSECLM_le hab hα0 hα1 hd0 hdπ hu_isMAlpha
  obtain ⟨C_leb, hCleb, hleb⟩ := exists_opNorm_projSECLM_le_log
  obtain ⟨N₀, hN₀, C_nys, hCnys, hnys⟩ :=
    seNystrom_error_le hab hα0 hα1 hd0 hdπ hk₁ hk₂ hg.isMemHC hinj
  refine ⟨u_hc, u_icc, hu_mα, rfl, hu_icc_sol,
    fun u' hu' ↦ (hu_icc_uniq u' hu').trans (hu_icc_uniq u_icc hu_icc_sol).symm,
    N₀, hN₀, C_proj + 2 * Real.sqrt 2 * C_leb * C_nys, by positivity, fun N hN hh ↦ ?_⟩
  intro A
  set h := seStepSize d α N
  have hN1 : 1 ≤ N := hN₀.trans hN
  obtain ⟨huniq_w, hw_err⟩ := hnys N hN hh
  obtain ⟨_, hcol_iff_unit, hcol_eq⟩ :=
    seCollocation_system_equiv hab k₁ k₂ hk₁_icc hk₂_icc N hh g_icc
  obtain ⟨hnys_iff_col, hcol_rel⟩ :=
    seNystrom_collocation_equiv hab k₁ k₂ hk₁_icc hk₂_icc N hh g_icc
  have hA : IsUnit (1 - A) := hcol_iff_unit.mp (hnys_iff_col.mp huniq_w)
  refine ⟨hA, fun c hc ↦ ?_⟩
  have ⟨w, hw_sol, _⟩ := huniq_w
  obtain ⟨v, hv_sol, _⟩ := hnys_iff_col.mp huniq_w
  have hv_approx : v = vSEApprox hab N hh c := hcol_eq v c hA hv_sol hc
  have hv_proj : v = projSECLM hab N hh w := (hcol_rel w v huniq_w hw_sol hv_sol).1
  have htri : ‖u_icc - vSEApprox hab N hh c‖ ≤
      ‖u_icc - projSECLM hab N hh u_icc‖ + ‖projSECLM hab N hh‖ * ‖u_icc - w‖ := by
    rw [← hv_approx]
    exact ContinuousLinearMap.norm_sub_collocation_le (projSECLM hab N hh) u_icc hv_proj
  have hp1 : ‖u_icc - projSECLM hab N hh u_icc‖ ≤
      C_proj * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
    rw [hu_rest]; exact hproj_err N hN1 hh
  have hp2 : ‖projSECLM hab N hh‖ ≤ C_leb * Real.log (N + 1) := hleb hab hN1 hh
  have hp3 : ‖u_icc - w‖ ≤ C_nys * Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by
    dsimp only [u_icc]; rw [hu_icc_symm]; exact hw_err w hw_sol
  have hlogN : Real.log ((N : ℝ) + 1) ≤ 2 * Real.sqrt 2 * Real.sqrt N := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < N + 1))
    have h2 : Real.log ((N : ℝ) + 1) = 2 * Real.log (Real.sqrt ((N : ℝ) + 1)) := by
      calc Real.log ((N : ℝ) + 1)
          = Real.log (Real.sqrt ((N : ℝ) + 1) ^ 2) := by rw [Real.sq_sqrt (by positivity)]
        _ = 2 * Real.log (Real.sqrt ((N : ℝ) + 1)) := by rw [Real.log_pow]; norm_num
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have h3 : Real.sqrt ((N : ℝ) + 1) ≤ Real.sqrt (2 * (N : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_mul zero_le_two] at h3; linarith
  have hp2' : ‖projSECLM hab N hh‖ ≤ (2 * Real.sqrt 2 * C_leb) * Real.sqrt N :=
    hp2.trans ((mul_le_mul_of_nonneg_left hlogN hCleb.le).trans_eq (by ring))
  calc ‖u_icc - vSEApprox hab N hh c‖
      ≤ C_proj * Real.sqrt N * Real.exp (-Real.sqrt (Real.pi * d * α * N)) +
          ((2 * Real.sqrt 2 * C_leb) * Real.sqrt N) *
            (C_nys * Real.exp (-Real.sqrt (Real.pi * d * α * N))) :=
        htri.trans (add_le_add hp1 (mul_le_mul hp2' hp3 (norm_nonneg _) (by positivity)))
    _ = (C_proj + 2 * Real.sqrt 2 * C_leb * C_nys) * Real.sqrt N *
          Real.exp (-Real.sqrt (Real.pi * d * α * N)) := by ring

end Papers.arxiv_2503_11569
